//! Two-pass MIPS32 assembler with MARS syntax, directives and pseudo-instructions.

use crate::cpu::Memory;
use std::collections::HashMap;
use std::path::Path;

pub const TEXT_BASE: u32 = 0x0040_0000;
pub const DATA_BASE: u32 = 0x1001_0000;

pub struct Program {
    pub mem: Memory,
    pub text_end: u32,
    /// Source line (1-based) of each instruction word, by address.
    pub lines: HashMap<u32, usize>,
    pub symbols: HashMap<String, u32>,
}

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Ident(String),
    Reg(u8),
    FReg(u8),
    Int(i64),
    Float(f64),
    Str(Vec<u8>),
    Sym(char),
}

/// `label + off`, or a plain number when `sym` is None.
#[derive(Clone, Debug)]
struct Expr {
    sym: Option<String>,
    off: i64,
}

#[derive(Clone, Debug)]
enum Op {
    Reg(u8),
    FReg(u8),
    Val(Expr),
    Mem(Expr, u8),
}

#[derive(Debug)]
enum Arg {
    Str(Vec<u8>),
    Float(f64, u32),
    Val(Expr, u32), // value, repeat count (`.word 0:10`)
}

enum Kind {
    Empty,
    Dir(String, Vec<Arg>),
    Ins(String, Vec<Op>),
    /// A data line that starts with a value: more values for the last data directive.
    More(Vec<Arg>),
}

struct Stmt {
    line: usize,
    labels: Vec<String>,
    kind: Kind,
}

type Res<T> = Result<T, String>;

/// Reads a source file. Many course files are not UTF-8, usually because of accents in
/// comments: those are read as Latin-1, where every byte is a character. Drops a UTF-8 BOM.
pub fn read_source(path: impl AsRef<Path>) -> std::io::Result<String> {
    let bytes = std::fs::read(path)?;
    let bytes = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
    Ok(match std::str::from_utf8(bytes) {
        Ok(s) => s.to_string(),
        Err(_) => bytes.iter().map(|&b| b as char).collect(),
    })
}

pub fn assemble(src: &str, file: &str) -> Result<Program, Vec<String>> {
    let mut errors = Vec::new();
    let mut eqv: HashMap<String, Vec<Tok>> = HashMap::new();
    let mut stmts = Vec::new();
    for (n, text) in src.lines().enumerate() {
        match lex(text).and_then(|t| parse(t, &mut eqv)) {
            Ok((labels, kind)) => stmts.push(Stmt { line: n + 1, labels, kind }),
            Err(e) => errors.push(format!("Error in {file} line {}: {e}", n + 1)),
        }
    }
    let mut a = Asm {
        pass2: false,
        syms: HashMap::new(),
        mem: Memory::default(),
        lines: HashMap::new(),
        text_pc: TEXT_BASE,
        data_pc: DATA_BASE,
        in_text: true,
        text_end: TEXT_BASE,
        last_data: None,
        errors,
    };
    a.pass(&stmts, file);
    if a.errors.is_empty() {
        a.pass2 = true;
        a.pass(&stmts, file);
    }
    if !a.errors.is_empty() {
        return Err(a.errors);
    }
    Ok(Program { mem: a.mem, text_end: a.text_end, lines: a.lines, symbols: a.syms })
}

// ---------------------------------------------------------------- lexing

fn lex(line: &str) -> Res<Vec<Tok>> {
    let b = line.as_bytes();
    let word_end = |mut j: usize| {
        while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'_' || b[j] == b'.') {
            j += 1;
        }
        j
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        match c {
            b'#' => break,
            b' ' | b'\t' | b'\r' => i += 1,
            b':' | b',' | b'(' | b')' | b'+' | b'-' => {
                out.push(Tok::Sym(c as char));
                i += 1;
            }
            b'"' | b'\'' => {
                let (s, n) = lex_str(&b[i + 1..], c)?;
                i += n + 2;
                if c == b'"' {
                    out.push(Tok::Str(s));
                } else if s.len() == 1 {
                    out.push(Tok::Int(s[0] as i64));
                } else {
                    return Err("invalid character literal".into());
                }
            }
            b'$' => {
                let j = word_end(i + 1);
                let name = &line[i + 1..j];
                out.push(reg_name(name).ok_or(format!("unknown register ${name}"))?);
                i = j;
            }
            b'0'..=b'9' => {
                let mut j = word_end(i);
                // The sign of an exponent belongs to the number (1.5e-3), but 0x1e-3 is a subtraction.
                if !matches!(line.get(i..i + 2), Some("0x" | "0X"))
                    && matches!(b[j - 1], b'e' | b'E')
                    && matches!(b.get(j), Some(b'+' | b'-'))
                    && b.get(j + 1).is_some_and(u8::is_ascii_digit)
                {
                    j = word_end(j + 1);
                }
                let w = &line[i..j];
                out.push(if let Some(h) = w.strip_prefix("0x").or(w.strip_prefix("0X")) {
                    Tok::Int(u64::from_str_radix(h, 16).map_err(|_| format!("bad number {w}"))? as i64)
                } else if let Ok(n) = w.parse::<i64>() {
                    Tok::Int(n)
                } else {
                    Tok::Float(w.parse().map_err(|_| format!("bad number {w}"))?)
                });
                i = j;
            }
            _ if c.is_ascii_alphabetic() || c == b'_' || c == b'.' => {
                let j = word_end(i);
                out.push(Tok::Ident(line[i..j].to_string()));
                i = j;
            }
            _ => return Err(format!("unexpected character '{}'", c as char)),
        }
    }
    Ok(out)
}

/// Reads a quoted literal body; returns the bytes and the length consumed before the closing quote.
fn lex_str(b: &[u8], quote: u8) -> Res<(Vec<u8>, usize)> {
    let mut s = Vec::new();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            c if c == quote => return Ok((s, i)),
            b'\\' if i + 1 < b.len() => {
                i += 1;
                s.push(match b[i] {
                    b'n' => b'\n',
                    b't' => b'\t',
                    b'r' => b'\r',
                    b'0' => 0,
                    c @ (b'\\' | b'"' | b'\'') => c,
                    c => return Err(format!("unknown escape \\{}", c as char)),
                });
            }
            c => s.push(c),
        }
        i += 1;
    }
    Err("unterminated literal".into())
}

pub const REG_NAMES: [&str; 32] = [
    "zero", "at", "v0", "v1", "a0", "a1", "a2", "a3", "t0", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "s0",
    "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp", "fp", "ra",
];

fn reg_name(name: &str) -> Option<Tok> {
    if let Ok(n) = name.parse::<u8>() {
        return (n < 32).then_some(Tok::Reg(n));
    }
    if let Some(Ok(n)) = name.strip_prefix('f').map(str::parse::<u8>) {
        return (n < 32).then_some(Tok::FReg(n));
    }
    if name == "s8" {
        return Some(Tok::Reg(30));
    }
    REG_NAMES.iter().position(|r| *r == name).map(|n| Tok::Reg(n as u8))
}

// ---------------------------------------------------------------- parsing

/// Replaces `.eqv` names, including names used by other `.eqv` values. `active` holds the
/// names being replaced, to report a cycle instead of recursing forever.
fn substitute<'a>(t: &'a [Tok], eqv: &'a HashMap<String, Vec<Tok>>, active: &mut Vec<&'a str>) -> Res<Vec<Tok>> {
    let mut out = Vec::new();
    for tok in t {
        match tok {
            Tok::Ident(s) if eqv.contains_key(s) => {
                if active.contains(&s.as_str()) {
                    return Err(format!(".eqv \"{s}\" is defined in terms of itself"));
                }
                active.push(s);
                out.extend(substitute(&eqv[s], eqv, active)?);
                active.pop();
            }
            _ => out.push(tok.clone()),
        }
    }
    Ok(out)
}

fn parse(mut t: Vec<Tok>, eqv: &mut HashMap<String, Vec<Tok>>) -> Res<(Vec<String>, Kind)> {
    if let Some(Tok::Ident(d)) = t.first()
        && d == ".eqv" {
            let Some(Tok::Ident(name)) = t.get(1) else { return Err(".eqv needs a name".into()) };
            eqv.insert(name.clone(), t[2..].to_vec());
            return Ok((vec![], Kind::Empty));
        }
    if !eqv.is_empty() {
        t = substitute(&t, eqv, &mut Vec::new())?;
    }

    let mut labels = Vec::new();
    let mut i = 0;
    while let (Some(Tok::Ident(l)), Some(Tok::Sym(':'))) = (t.get(i), t.get(i + 1)) {
        labels.push(l.clone());
        i += 2;
    }
    let Some(head) = t.get(i) else { return Ok((labels, Kind::Empty)) };
    let Tok::Ident(name) = head else { return Ok((labels, Kind::More(dir_args(&t, i)?))) };
    let name = name.to_lowercase();
    i += 1;
    if name.starts_with('.') {
        return Ok((labels, Kind::Dir(name, dir_args(&t, i)?)));
    }

    let comma = |i: &mut usize| {
        if t.get(*i) == Some(&Tok::Sym(',')) {
            *i += 1;
        }
    };

    let mut ops = Vec::new();
    while i < t.len() {
        ops.push(match &t[i] {
            Tok::Reg(r) => {
                i += 1;
                Op::Reg(*r)
            }
            Tok::FReg(r) => {
                i += 1;
                Op::FReg(*r)
            }
            Tok::Sym('(') => Op::Mem(Expr { sym: None, off: 0 }, base(&t, &mut i)?),
            _ => {
                let e = expr(&t, &mut i)?;
                if t.get(i) == Some(&Tok::Sym('(')) {
                    Op::Mem(e, base(&t, &mut i)?)
                } else {
                    Op::Val(e)
                }
            }
        });
        comma(&mut i);
    }
    Ok((labels, Kind::Ins(name, ops)))
}

/// Parses a directive's values, from `t[i]` to the end of the line.
fn dir_args(t: &[Tok], mut i: usize) -> Res<Vec<Arg>> {
    let mut args = Vec::new();
    while i < t.len() {
        args.push(match &t[i..] {
            [Tok::Str(s), ..] => {
                i += 1;
                Arg::Str(s.clone())
            }
            [Tok::Float(f), ..] => {
                i += 1;
                Arg::Float(*f, repeat(t, &mut i)?)
            }
            [Tok::Sym('-'), Tok::Float(f), ..] => {
                i += 2;
                Arg::Float(-f, repeat(t, &mut i)?)
            }
            _ => {
                let e = expr(t, &mut i)?;
                Arg::Val(e, repeat(t, &mut i)?)
            }
        });
        if t.get(i) == Some(&Tok::Sym(',')) {
            i += 1;
        }
    }
    Ok(args)
}

/// Parses the `:count` after a directive's value; 1 when there is none.
fn repeat(t: &[Tok], i: &mut usize) -> Res<u32> {
    if t.get(*i) != Some(&Tok::Sym(':')) {
        return Ok(1);
    }
    *i += 1;
    let n = expr(t, i)?;
    match n.sym {
        None if n.off > 0 && n.off <= 1 << 24 => Ok(n.off as u32),
        _ => Err("repeat count must be a positive constant".into()),
    }
}

/// Parses `($reg)`.
fn base(t: &[Tok], i: &mut usize) -> Res<u8> {
    match &t[*i..] {
        [Tok::Sym('('), Tok::Reg(r), Tok::Sym(')'), ..] => {
            *i += 3;
            Ok(*r)
        }
        _ => Err("expected ($register)".into()),
    }
}

fn expr(t: &[Tok], i: &mut usize) -> Res<Expr> {
    let mut e = Expr { sym: None, off: 0 };
    let mut sign = 1;
    loop {
        while let Some(Tok::Sym(c @ ('+' | '-'))) = t.get(*i) {
            if *c == '-' {
                sign = -sign;
            }
            *i += 1;
        }
        match t.get(*i) {
            Some(Tok::Int(n)) => e.off = e.off.wrapping_add(sign * n),
            Some(Tok::Ident(s)) if e.sym.is_none() && sign == 1 => e.sym = Some(s.clone()),
            Some(tok) => return Err(format!("unexpected {tok:?}")),
            None => return Err("missing operand".into()),
        }
        *i += 1;
        sign = match t.get(*i) {
            Some(Tok::Sym('+')) => 1,
            Some(Tok::Sym('-')) => -1,
            _ => return Ok(e),
        };
        *i += 1;
    }
}

// ---------------------------------------------------------------- encoding

fn r(op: u32, rs: u32, rt: u32, rd: u32, sh: u32, funct: u32) -> u32 {
    op << 26 | rs << 21 | rt << 16 | rd << 11 | sh << 6 | funct
}
fn i(op: u32, rs: u32, rt: u32, imm: u32) -> u32 {
    op << 26 | rs << 21 | rt << 16 | (imm & 0xffff)
}
fn fits_i16(v: i64) -> bool {
    (-0x8000..=0x7fff).contains(&v)
}
fn to_u32(v: i64) -> Res<u32> {
    if (-(1 << 31)..1 << 32).contains(&v) {
        Ok(v as u32)
    } else {
        Err(format!("value {v} out of 32-bit range"))
    }
}

const AT: u32 = 1;

struct Asm {
    pass2: bool,
    syms: HashMap<String, u32>,
    mem: Memory,
    lines: HashMap<u32, usize>,
    text_pc: u32,
    data_pc: u32,
    in_text: bool,
    text_end: u32,
    /// The data directive that a line starting with a value continues, as in MARS.
    last_data: Option<String>,
    errors: Vec<String>,
}

/// Words emitted for one source instruction; `pc()` is the address of the next one.
struct Out {
    base: u32,
    w: Vec<u32>,
}
impl Out {
    fn pc(&self) -> u32 {
        self.base + 4 * self.w.len() as u32
    }
}

impl Asm {
    fn pass(&mut self, stmts: &[Stmt], file: &str) {
        self.text_pc = TEXT_BASE;
        self.data_pc = DATA_BASE;
        self.in_text = true;
        self.last_data = None;
        let mut pending: Vec<String> = Vec::new();
        for s in stmts {
            pending.extend(s.labels.iter().cloned());
            if let Err(e) = self.stmt(s, &mut pending) {
                self.errors.push(format!("Error in {file} line {}: {e}", s.line));
            }
        }
        if let Err(e) = self.define(&mut pending) {
            self.errors.push(format!("Error in {file}: {e}"));
        }
    }

    fn pc(&mut self) -> &mut u32 {
        if self.in_text { &mut self.text_pc } else { &mut self.data_pc }
    }

    fn define(&mut self, labels: &mut Vec<String>) -> Res<()> {
        let pc = *self.pc();
        for l in labels.drain(..) {
            if !self.pass2 && self.syms.insert(l.clone(), pc).is_some() {
                return Err(format!("label \"{l}\" already defined"));
            }
        }
        Ok(())
    }

    fn val(&self, e: &Expr) -> Res<i64> {
        match &e.sym {
            None => Ok(e.off),
            Some(s) => match self.syms.get(s) {
                Some(v) => Ok(*v as i64 + e.off),
                None if !self.pass2 => Ok(0),
                None => Err(format!("symbol \"{s}\" is undefined")),
            },
        }
    }

    fn stmt(&mut self, s: &Stmt, pending: &mut Vec<String>) -> Res<()> {
        match &s.kind {
            Kind::Empty => Ok(()),
            Kind::Ins(m, ops) => {
                if !self.in_text {
                    return Err(format!("\"{m}\": instruction in data segment"));
                }
                self.define(pending)?;
                let base = self.text_pc;
                let mut o = Out { base, w: Vec::new() };
                self.ins(&mut o, m, ops)?;
                if self.pass2 {
                    for (k, w) in o.w.iter().enumerate() {
                        let a = base + 4 * k as u32;
                        self.mem.set_word(a, *w);
                        self.lines.insert(a, s.line);
                    }
                }
                self.text_pc = o.pc();
                self.text_end = self.text_end.max(self.text_pc);
                Ok(())
            }
            Kind::Dir(d, args) => self.dir(d, args, pending),
            Kind::More(args) => match self.last_data.clone() {
                Some(d) if !self.in_text => self.dir(&d, args, pending),
                _ => Err("expected instruction or directive".into()),
            },
        }
    }

    fn dir(&mut self, d: &str, args: &[Arg], pending: &mut Vec<String>) -> Res<()> {
        let values = [".byte", ".half", ".word", ".float", ".double", ".ascii", ".asciiz"];
        self.last_data = values.contains(&d).then(|| d.to_string());
        let (align, size) = match d {
            ".byte" | ".ascii" | ".asciiz" | ".space" => (1, 1),
            ".half" => (2, 2),
            ".word" | ".float" => (4, 4),
            ".double" => (8, 8),
            ".align" => match args {
                [Arg::Val(Expr { sym: None, off: n @ 0..=3 }, 1)] => (1 << n, 0),
                _ => return Err(".align needs 0, 1, 2 or 3".into()),
            },
            ".text" | ".data" => {
                self.define(pending)?;
                self.in_text = d == ".text";
                if let [Arg::Val(e, 1)] = args {
                    *self.pc() = to_u32(self.val(e)?)?;
                }
                return Ok(());
            }
            ".globl" | ".global" => return Ok(()),
            _ => return Err(format!("unsupported directive {d}")),
        };
        if self.in_text {
            return Err(format!("{d} is only allowed in the data segment"));
        }
        self.data_pc = self.data_pc.next_multiple_of(align);
        self.define(pending)?;
        match d {
            ".align" => Ok(()),
            ".space" => match args {
                [Arg::Val(Expr { sym: None, off: n }, 1)] if (0..1 << 24).contains(n) => {
                    self.data_pc += *n as u32;
                    Ok(())
                }
                _ => Err(".space needs a non-negative size".into()),
            },
            ".ascii" | ".asciiz" => {
                for a in args {
                    let Arg::Str(s) = a else { return Err(format!("{d} needs strings")) };
                    self.emit(s);
                    if d == ".asciiz" {
                        self.emit(&[0]);
                    }
                }
                Ok(())
            }
            _ => {
                for a in args {
                    let (v, count) = match a {
                        Arg::Float(f, n) => (*f, *n),
                        Arg::Val(e, n) if size >= 4 && d != ".word" => (self.val(e)? as f64, *n),
                        Arg::Val(e, n) => {
                            let v = self.val(e)?;
                            let lim = 1i64 << (8 * size);
                            if !(-lim / 2..lim).contains(&v) {
                                return Err(format!("value {v} does not fit in {d}"));
                            }
                            (v as f64, *n)
                        }
                        Arg::Str(_) => return Err(format!("{d} does not take strings")),
                    };
                    let bytes = match d {
                        ".float" => (v as f32).to_le_bytes().to_vec(),
                        ".double" => v.to_le_bytes().to_vec(),
                        _ => (v as i64 as u64).to_le_bytes()[..size as usize].to_vec(),
                    };
                    for _ in 0..count {
                        self.emit(&bytes);
                    }
                }
                Ok(())
            }
        }
    }

    fn emit(&mut self, bytes: &[u8]) {
        for b in bytes {
            if self.pass2 {
                self.mem.set(self.data_pc, *b);
            }
            self.data_pc += 1;
        }
    }

    // ---------------------------------------------------------- instructions

    fn ins(&self, o: &mut Out, m: &str, ops: &[Op]) -> Res<()> {
        if m.contains('.') || FP_OPS.contains(&m) {
            return self.fp(o, m, ops);
        }
        let reg = |k: usize| match ops.get(k) {
            Some(Op::Reg(r)) => Ok(*r as u32),
            _ => Err(format!("\"{m}\": operand {} must be a register", k + 1)),
        };
        let val = |k: usize| match ops.get(k) {
            Some(Op::Val(e)) => Ok(e),
            _ => Err(format!("\"{m}\": operand {} must be a value or label", k + 1)),
        };
        let arity = |n: usize| {
            if ops.len() == n { Ok(()) } else { Err(format!("\"{m}\" expects {n} operands")) }
        };
        let imm = |k: usize, lo: i64, hi: i64| -> Res<u32> {
            let v = self.val(val(k)?)?;
            if (lo..=hi).contains(&v) { Ok(v as u32) } else { Err(format!("\"{m}\": operand {v} out of range")) }
        };
        let w = &mut o.w;

        // R-type with three registers; an immediate third operand becomes a pseudo-instruction.
        let alu3 = [
            ("add", 32, Some((8, true))),
            ("addu", 33, Some((9, true))),
            ("sub", 34, None),
            ("subu", 35, None),
            ("and", 36, Some((12, false))),
            ("or", 37, Some((13, false))),
            ("xor", 38, Some((14, false))),
            ("nor", 39, None),
            ("slt", 42, Some((10, true))),
            ("sltu", 43, Some((11, true))),
        ];
        if let Some(&(_, f, iop)) = alu3.iter().find(|x| x.0 == m) {
            arity(3)?;
            let (rd, rs) = (reg(0)?, reg(1)?);
            match &ops[2] {
                Op::Reg(rt) => w.push(r(0, rs, *rt as u32, rd, 0, f)),
                Op::Val(e) => self.alu_imm(o, rd, rs, f, iop, e)?,
                _ => return Err(format!("\"{m}\": bad third operand")),
            }
            return Ok(());
        }
        let alui = [
            ("addi", 8, 32, true),
            ("addiu", 9, 33, true),
            ("slti", 10, 42, true),
            ("sltiu", 11, 43, true),
            ("andi", 12, 36, false),
            ("ori", 13, 37, false),
            ("xori", 14, 38, false),
            ("subi", 0, 34, true),
            ("subiu", 0, 35, true),
        ];
        if let Some(&(_, op, f, signed)) = alui.iter().find(|x| x.0 == m) {
            arity(3)?;
            let iop = (op != 0).then_some((op, signed));
            return self.alu_imm(o, reg(0)?, reg(1)?, f, iop, val(2)?);
        }
        let shifts = [("sll", 0, 4), ("srl", 2, 6), ("sra", 3, 7), ("sllv", 4, 4), ("srlv", 6, 6), ("srav", 7, 7)];
        if let Some(&(_, fi, fv)) = shifts.iter().find(|x| x.0 == m) {
            arity(3)?;
            let (rd, rt) = (reg(0)?, reg(1)?);
            match &ops[2] {
                Op::Reg(rs) => w.push(r(0, *rs as u32, rt, rd, 0, fv)),
                _ if m.ends_with('v') => return Err(format!("\"{m}\": operand 3 must be a register")),
                _ => w.push(r(0, 0, rt, rd, imm(2, 0, 31)?, fi)),
            }
            return Ok(());
        }
        let mems = [
            ("lb", 32),
            ("lh", 33),
            ("lwl", 34),
            ("lw", 35),
            ("lbu", 36),
            ("lhu", 37),
            ("lwr", 38),
            ("sb", 40),
            ("sh", 41),
            ("swl", 42),
            ("sw", 43),
            ("swr", 46),
            ("ll", 48),
            ("sc", 56),
        ];
        if let Some(&(_, op)) = mems.iter().find(|x| x.0 == m) {
            arity(2)?;
            return self.mem_op(o, op, reg(0)?, &ops[1]);
        }
        let hilo = [("mult", 24), ("multu", 25), ("div", 26), ("divu", 27)];
        let madd = [("madd", 0), ("maddu", 1), ("msub", 4), ("msubu", 5)];
        if ops.len() == 2
            && let Some(&(_, f)) = hilo.iter().find(|x| x.0 == m) {
                w.push(r(0, reg(0)?, reg(1)?, 0, 0, f));
                return Ok(());
            }
        if let Some(&(_, f)) = madd.iter().find(|x| x.0 == m) {
            arity(2)?;
            w.push(r(28, reg(0)?, reg(1)?, 0, 0, f));
            return Ok(());
        }
        // Branches comparing a register with a register or constant.
        let cmp = [
            ("blt", 42, false, 5),
            ("bltu", 43, false, 5),
            ("bge", 42, false, 4),
            ("bgeu", 43, false, 4),
            ("bgt", 42, true, 5),
            ("bgtu", 43, true, 5),
            ("ble", 42, true, 4),
            ("bleu", 43, true, 4),
        ];
        if let Some(&(_, f, swap, bop)) = cmp.iter().find(|x| x.0 == m) {
            arity(3)?;
            let rs = reg(0)?;
            let rt = self.reg_or_at(o, &ops[1])?;
            let (a, b) = if swap { (rt, rs) } else { (rs, rt) };
            o.w.push(r(0, a, b, AT, 0, f));
            return self.branch(o, bop, AT, 0, val(2)?);
        }
        let sets = [
            ("seq", 0),
            ("sne", 1),
            ("sge", 2),
            ("sgeu", 3),
            ("sgt", 4),
            ("sgtu", 5),
            ("sle", 6),
            ("sleu", 7),
        ];
        if let Some(&(_, k)) = sets.iter().find(|x| x.0 == m) {
            arity(3)?;
            let (rd, rs) = (reg(0)?, reg(1)?);
            let rt = self.reg_or_at(o, &ops[2])?;
            let f = if k % 2 == 1 && k > 1 { 43 } else { 42 };
            let w = &mut o.w;
            match k {
                0 => w.extend([r(0, rs, rt, rd, 0, 35), i(11, rd, rd, 1)]),
                1 => w.extend([r(0, rs, rt, rd, 0, 35), r(0, 0, rd, rd, 0, 43)]),
                2 | 3 => w.extend([r(0, rs, rt, rd, 0, f), i(14, rd, rd, 1)]),
                4 | 5 => w.push(r(0, rt, rs, rd, 0, f)),
                _ => w.extend([r(0, rt, rs, rd, 0, f), i(14, rd, rd, 1)]),
            }
            return Ok(());
        }

        match m {
            "nop" => {
                arity(0)?;
                w.push(0);
            }
            "syscall" => {
                arity(0)?;
                w.push(12);
            }
            "break" => {
                let code = if ops.is_empty() { 0 } else { imm(0, 0, 0xfffff)? };
                w.push(code << 6 | 13);
            }
            "mfhi" | "mflo" => {
                arity(1)?;
                w.push(r(0, 0, 0, reg(0)?, 0, if m == "mfhi" { 16 } else { 18 }));
            }
            "mthi" | "mtlo" => {
                arity(1)?;
                w.push(r(0, reg(0)?, 0, 0, 0, if m == "mthi" { 17 } else { 19 }));
            }
            "jr" => {
                arity(1)?;
                w.push(r(0, reg(0)?, 0, 0, 0, 8));
            }
            "jalr" => match ops.len() {
                1 => w.push(r(0, reg(0)?, 0, 31, 0, 9)),
                _ => {
                    arity(2)?;
                    w.push(r(0, reg(1)?, 0, reg(0)?, 0, 9));
                }
            },
            "movz" | "movn" => {
                arity(3)?;
                w.push(r(0, reg(1)?, reg(2)?, reg(0)?, 0, if m == "movz" { 10 } else { 11 }));
            }
            "clz" | "clo" => {
                arity(2)?;
                let rd = reg(0)?;
                w.push(r(28, reg(1)?, rd, rd, 0, if m == "clz" { 32 } else { 33 }));
            }
            "mul" => {
                arity(3)?;
                let (rd, rs) = (reg(0)?, reg(1)?);
                let rt = self.reg_or_at(o, &ops[2])?;
                o.w.push(r(28, rs, rt, rd, 0, 2));
            }
            "mulu" => {
                arity(3)?;
                let (rd, rs) = (reg(0)?, reg(1)?);
                let rt = self.reg_or_at(o, &ops[2])?;
                o.w.extend([r(0, rs, rt, 0, 0, 25), r(0, 0, 0, rd, 0, 18)]);
            }
            "div" | "divu" | "rem" | "remu" => {
                arity(3)?;
                let (rd, rs) = (reg(0)?, reg(1)?);
                if let Op::Reg(rt) = ops[2] {
                    // MARS traps division by a zero register with `break`.
                    o.w.extend([i(5, rt as u32, 0, 1), 13]);
                }
                let rt = self.reg_or_at(o, &ops[2])?;
                let f = if m.ends_with('u') { 27 } else { 26 };
                let mf = if m.starts_with("rem") { 16 } else { 18 };
                o.w.extend([r(0, rs, rt, 0, 0, f), r(0, 0, 0, rd, 0, mf)]);
            }
            "lui" => {
                arity(2)?;
                w.push(i(15, 0, reg(0)?, imm(1, -0x8000, 0xffff)?));
            }
            "li" => {
                arity(2)?;
                self.li(o, reg(0)?, val(1)?)?;
            }
            "la" => {
                arity(2)?;
                let rt = reg(0)?;
                match &ops[1] {
                    Op::Val(e) => self.li(o, rt, e)?,
                    Op::Mem(e, b) => {
                        let v = self.val(e)?;
                        if e.sym.is_none() && fits_i16(v) {
                            w.push(i(9, *b as u32, rt, v as u32));
                        } else {
                            let v = to_u32(v)?;
                            w.extend([i(15, 0, AT, v >> 16), i(13, AT, AT, v), r(0, AT, *b as u32, rt, 0, 33)]);
                        }
                    }
                    _ => return Err("\"la\": operand 2 must be an address".into()),
                }
            }
            "move" => {
                arity(2)?;
                w.push(r(0, 0, reg(1)?, reg(0)?, 0, 33));
            }
            "neg" | "negu" => {
                arity(2)?;
                w.push(r(0, 0, reg(1)?, reg(0)?, 0, if m == "neg" { 34 } else { 35 }));
            }
            "not" => {
                arity(2)?;
                w.push(r(0, reg(1)?, 0, reg(0)?, 0, 39));
            }
            "abs" => {
                arity(2)?;
                let (rd, rs) = (reg(0)?, reg(1)?);
                w.extend([r(0, 0, rs, AT, 31, 3), r(0, AT, rs, rd, 0, 38), r(0, rd, AT, rd, 0, 35)]);
            }
            "rol" | "ror" => {
                arity(3)?;
                let (rd, rt) = (reg(0)?, reg(1)?);
                // rol: x << n | x >> (32-n); ror swaps the two shifts.
                let (fwd, back) = if m == "rol" { (0, 2) } else { (2, 0) };
                match &ops[2] {
                    Op::Reg(rs) => {
                        let rs = *rs as u32;
                        w.extend([
                            r(0, 0, rs, AT, 0, 35),
                            r(0, AT, rt, AT, 0, back + 4),
                            r(0, rs, rt, rd, 0, fwd + 4),
                            r(0, rd, AT, rd, 0, 37),
                        ]);
                    }
                    _ => {
                        let n = imm(2, 0, 31)?;
                        w.extend([r(0, 0, rt, AT, (32 - n) & 31, back), r(0, 0, rt, rd, n, fwd), r(0, rd, AT, rd, 0, 37)]);
                    }
                }
            }
            "beq" | "bne" => {
                arity(3)?;
                let rs = reg(0)?;
                let rt = self.reg_or_at(o, &ops[1])?;
                self.branch(o, if m == "beq" { 4 } else { 5 }, rs, rt, val(2)?)?;
            }
            "beqz" | "bnez" => {
                arity(2)?;
                self.branch(o, if m == "beqz" { 4 } else { 5 }, reg(0)?, 0, val(1)?)?;
            }
            "b" => {
                arity(1)?;
                self.branch(o, 4, 0, 0, val(0)?)?;
            }
            "blez" | "bgtz" => {
                arity(2)?;
                self.branch(o, if m == "blez" { 6 } else { 7 }, reg(0)?, 0, val(1)?)?;
            }
            "bltz" | "bgez" | "bltzal" | "bgezal" => {
                arity(2)?;
                let rt = match m {
                    "bltz" => 0,
                    "bgez" => 1,
                    "bltzal" => 16,
                    _ => 17,
                };
                self.branch(o, 1, reg(0)?, rt, val(1)?)?;
            }
            "j" | "jal" => {
                arity(1)?;
                let t = to_u32(self.val(val(0)?)?)?;
                if self.pass2 && (t & 3 != 0 || (t ^ (o.base + 4)) & 0xf000_0000 != 0) {
                    return Err(format!("\"{m}\": jump target 0x{t:08x} out of range"));
                }
                w.push((if m == "j" { 2 } else { 3 }) << 26 | (t >> 2) & 0x3ff_ffff);
            }
            _ => return Err(format!("\"{m}\" is not a recognized instruction")),
        }
        Ok(())
    }

    /// `rd = rs <op> e`: one I-type word when the constant fits, else `li $at` plus the R-type form.
    fn alu_imm(&self, o: &mut Out, rd: u32, rs: u32, funct: u32, iop: Option<(u32, bool)>, e: &Expr) -> Res<()> {
        let v = self.val(e)?;
        if let (Some((op, signed)), None) = (iop, &e.sym)
            && ((signed && fits_i16(v)) || (!signed && (0..=0xffff).contains(&v))) {
                o.w.push(i(op, rs, rd, v as u32));
                return Ok(());
            }
        self.li(o, AT, e)?;
        o.w.push(r(0, rs, AT, rd, 0, funct));
        Ok(())
    }

    fn li(&self, o: &mut Out, rt: u32, e: &Expr) -> Res<()> {
        let v = to_u32(self.val(e)?)?;
        // Labels always take the long form so pass 1 and pass 2 agree on size.
        if e.sym.is_none() && fits_i16(v as i32 as i64) {
            o.w.push(i(9, 0, rt, v));
        } else if e.sym.is_none() && v <= 0xffff {
            o.w.push(i(13, 0, rt, v));
        } else {
            o.w.extend([i(15, 0, AT, v >> 16), i(13, AT, rt, v)]);
        }
        Ok(())
    }

    fn reg_or_at(&self, o: &mut Out, op: &Op) -> Res<u32> {
        match op {
            Op::Reg(r) => Ok(*r as u32),
            Op::Val(e) => {
                self.li(o, AT, e)?;
                Ok(AT)
            }
            _ => Err("expected register or constant".into()),
        }
    }

    fn mem_op(&self, o: &mut Out, op: u32, rt: u32, addr: &Op) -> Res<()> {
        let (e, base) = match addr {
            Op::Mem(e, b) => (e, *b as u32),
            Op::Val(e) => (e, 0),
            _ => return Err("expected memory address".into()),
        };
        let v = self.val(e)?;
        if e.sym.is_none() && fits_i16(v) {
            o.w.push(i(op, base, rt, v as u32));
            return Ok(());
        }
        let v = to_u32(v)?;
        // The low half is sign-extended by the load, so round the high half up.
        o.w.push(i(15, 0, AT, v.wrapping_add(0x8000) >> 16));
        if base != 0 {
            o.w.push(r(0, AT, base, AT, 0, 33));
        }
        o.w.push(i(op, AT, rt, v));
        Ok(())
    }

    fn branch(&self, o: &mut Out, op: u32, rs: u32, rt: u32, e: &Expr) -> Res<()> {
        let target = self.val(e)?;
        let off = (target - o.pc() as i64 - 4) >> 2;
        if self.pass2 && (target & 3 != 0 || !fits_i16(off)) {
            return Err(format!("branch target 0x{target:08x} out of range"));
        }
        o.w.push(i(op, rs, rt, off as u32));
        Ok(())
    }

    /// Coprocessor 1 (floating point) instructions and their pseudo-instructions.
    fn fp(&self, o: &mut Out, m: &str, ops: &[Op]) -> Res<()> {
        let unknown = || format!("\"{m}\" is not a recognized instruction");
        let sd = |s: &str| match s {
            "s" => Ok(16),
            "d" => Ok(17),
            _ => Err(unknown()),
        };
        let fmt = |s: &str| if s == "w" { Ok(20) } else { sd(s) };
        let reg = |k: usize| match ops.get(k) {
            Some(Op::Reg(r)) => Ok(*r as u32),
            _ => Err(format!("\"{m}\": operand {} must be a register", k + 1)),
        };
        // Doubles live in register pairs named by the even register.
        let freg = |k: usize, f: u32| match ops.get(k) {
            Some(Op::FReg(r)) if f == 17 && r % 2 == 1 => Err(format!("\"{m}\": $f{r} is odd; doubles need an even register")),
            Some(Op::FReg(r)) => Ok(*r as u32),
            _ => Err(format!("\"{m}\": operand {} must be a floating-point register", k + 1)),
        };
        let cc_at = |k: usize| match ops.get(k) {
            None => Ok(0),
            Some(Op::Val(Expr { sym: None, off: n @ 0..=7 })) => Ok(*n as u32),
            _ => Err(format!("\"{m}\": condition flag must be 0-7")),
        };
        let arity = |lo: usize, hi: usize| {
            if (lo..=hi).contains(&ops.len()) { Ok(()) } else { Err(format!("\"{m}\": wrong number of operands")) }
        };
        let cop = |f: u32, ft: u32, fs: u32, fd: u32, funct: u32| 17 << 26 | f << 21 | ft << 16 | fs << 11 | fd << 6 | funct;
        let pos = |list: &[&str], x: &str| list.iter().position(|y| *y == x).unwrap() as u32;

        let word = match m.split('.').collect::<Vec<_>>().as_slice() {
            [op @ ("add" | "sub" | "mul" | "div"), f] => {
                let f = sd(f)?;
                arity(3, 3)?;
                cop(f, freg(2, f)?, freg(1, f)?, freg(0, f)?, pos(&["add", "sub", "mul", "div"], op))
            }
            [op @ ("sqrt" | "abs" | "mov" | "neg"), f] => {
                let f = sd(f)?;
                arity(2, 2)?;
                cop(f, 0, freg(1, f)?, freg(0, f)?, 4 + pos(&["sqrt", "abs", "mov", "neg"], op))
            }
            [op @ ("round" | "trunc" | "ceil" | "floor"), "w", f] => {
                let f = sd(f)?;
                arity(2, 2)?;
                cop(f, 0, freg(1, f)?, freg(0, 20)?, 12 + pos(&["round", "trunc", "ceil", "floor"], op))
            }
            ["cvt", to, from] if to != from => {
                let (t, f) = (fmt(to)?, fmt(from)?);
                arity(2, 2)?;
                cop(f, 0, freg(1, f)?, freg(0, t)?, [32, 33, 36][(t - 16).min(2) as usize])
            }
            ["c", cond @ ("eq" | "lt" | "le"), f] => {
                let f = sd(f)?;
                arity(2, 3)?;
                let (cc, k) = if ops.len() == 3 { (cc_at(0)?, 1) } else { (0, 0) };
                let code = [2, 12, 14][pos(&["eq", "lt", "le"], cond) as usize];
                cop(f, freg(k + 1, f)?, freg(k, f)?, cc << 2, 0x30 | code)
            }
            [op @ ("movf" | "movt"), f] => {
                let f = sd(f)?;
                arity(2, 3)?;
                cop(f, cc_at(2)? << 2 | (*op == "movt") as u32, freg(1, f)?, freg(0, f)?, 17)
            }
            [op @ ("movz" | "movn"), f] => {
                let f = sd(f)?;
                arity(3, 3)?;
                cop(f, reg(2)?, freg(1, f)?, freg(0, f)?, if *op == "movz" { 18 } else { 19 })
            }
            [op @ ("movf" | "movt")] => {
                arity(2, 3)?;
                r(0, reg(1)?, cc_at(2)? << 2 | (*op == "movt") as u32, reg(0)?, 0, 1)
            }
            [op @ ("mfc1" | "mtc1")] => {
                arity(2, 2)?;
                cop(if *op == "mfc1" { 0 } else { 4 }, reg(0)?, freg(1, 16)?, 0, 0)
            }
            [op @ ("mfc1" | "mtc1"), "d"] => {
                arity(2, 2)?;
                let (rt, fs) = (reg(0)?, freg(1, 17)?);
                if rt == 31 {
                    return Err(format!("\"{m}\": needs two registers, $31 is the last"));
                }
                let f = if *op == "mfc1" { 0 } else { 4 };
                o.w.push(cop(f, rt, fs, 0, 0));
                cop(f, rt + 1, fs + 1, 0, 0)
            }
            [op @ ("bc1t" | "bc1f")] => {
                arity(1, 2)?;
                let cc = if ops.len() == 2 { cc_at(0)? } else { 0 };
                let Some(Op::Val(e)) = ops.last() else { return Err(format!("\"{m}\": expected a label")) };
                return self.branch(o, 17, 8, cc << 2 | (*op == "bc1t") as u32, e);
            }
            [op @ ("lwc1" | "swc1" | "ldc1" | "sdc1")] | ["l" | "s", op @ ("s" | "d")] => {
                arity(2, 2)?;
                let (code, f) = match (m.as_bytes()[0], *op) {
                    (b'l', "lwc1" | "s") => (49, 16),
                    (b's', "swc1" | "s") => (57, 16),
                    (b'l', _) => (53, 17),
                    _ => (61, 17),
                };
                return self.mem_op(o, code, freg(0, f)?, &ops[1]);
            }
            _ => return Err(unknown()),
        };
        o.w.push(word);
        Ok(())
    }
}

const FP_OPS: [&str; 10] = ["mfc1", "mtc1", "bc1t", "bc1f", "lwc1", "swc1", "ldc1", "sdc1", "movf", "movt"];
