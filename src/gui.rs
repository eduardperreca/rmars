//! Desktop IDE in the spirit of MARS: editor, assembler, step/backstep execution, breakpoints,
//! register and memory views, Run I/O and a bitmap display.

use eframe::egui::{
    self, Align, Color32, FontId, Key, KeyboardShortcut, Modifiers, RichText, TextFormat, Ui, text::LayoutJob,
    vec2,
};
use egui_extras::{Column, TableBuilder};
use egui_phosphor::regular as icon;
use rmars::asm::{self, DATA_BASE, Program, REG_NAMES, TEXT_BASE};
use rmars::cpu::Cpu;
use crate::datapath;
use rmars::disasm::disasm;
use rmars::flow::{Flow, Kind, Loc, flow_named, live, mnemonic};
use rmars::pipeline;
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::io::Cursor;
use std::path::PathBuf;
use std::time::{Duration, Instant};

const HELLO: &str = "# Welcome to rmars. Press F3 to assemble, then F5 to run or F7 to step.
# Help > Help explains every panel, instruction and syscall.

        .data
greet:  .asciiz \"Hello, MIPS! What is your name? \"
hi:     .asciiz \"Nice to meet you, \"
name:   .space 32

        .text
main:   li   $v0, 4          # print string
        la   $a0, greet
        syscall

        li   $v0, 8          # read string into name
        la   $a0, name
        li   $a1, 32
        syscall

        li   $v0, 4
        la   $a0, hi
        syscall
        la   $a0, name
        syscall

        li   $v0, 10         # exit
        syscall
";

const MAX_SPEED: f64 = 1000.0; // slider value meaning "as fast as possible"
const HISTORY: usize = 5000; // steps that can be undone
const RUN_IO_LIMIT: usize = 256 * 1024; // ponytail: trims old output, a ring buffer of lines if it matters
const DATA_ROWS: usize = 4096; // 8 words per row: 128 KiB of memory from the chosen base

pub fn run() -> eframe::Result {
    let opts = eframe::NativeOptions {
        viewport: egui::ViewportBuilder::default()
            .with_title("rmars")
            .with_inner_size([1280.0, 820.0])
            .with_min_inner_size([800.0, 500.0])
            .with_drag_and_drop(true),
        ..Default::default()
    };
    eframe::run_native(
        "rmars",
        opts,
        Box::new(|cc| {
            let mut fonts = egui::FontDefinitions::default();
            egui_phosphor::add_to_fonts(&mut fonts, egui_phosphor::Variant::Regular);
            cc.egui_ctx.set_fonts(fonts);
            style(&cc.egui_ctx);
            Ok(Box::new(App::default()))
        }),
    )
}

// ---------------------------------------------------------------- simulation state

#[derive(Clone, Copy, PartialEq)]
enum State {
    Paused,
    Running,
    /// A read syscall is next and the input buffer has no line for it.
    Input,
    Done,
}

/// Everything a step can change except memory, which is restored from `writes`.
struct Snap {
    regs: [u32; 32],
    hi: u32,
    lo: u32,
    pc: u32,
    f: [u32; 32],
    fcc: u8,
    heap: u32,
    writes: Vec<(u32, u8)>,
    kind: Kind,
    /// What the step read, with the step that had last written each (None: never written).
    reads: Vec<(Loc, Option<u64>)>,
    /// What the step wrote, with the step that had written it before (restored by Back).
    wrote: Vec<(Loc, Option<u64>)>,
    /// Values that changed: location, old, new.
    effects: Vec<(Loc, u32, u32)>,
}

struct Sim {
    cpu: Cpu,
    prog: Program,
    source: Vec<String>,
    input: Cursor<Vec<u8>>,
    history: VecDeque<Snap>,
    state: State,
    /// Go after the pending input arrives (otherwise just one step).
    resume: bool,
    /// Go was just pressed: do not stop on the breakpoint we are sitting on.
    leaving_breakpoint: bool,
    steps: u64,
    changed: Vec<usize>, // register indices changed by the last step (see `reg_value`)
    written: Vec<u32>,   // word addresses written by the last step
    /// The step that last wrote each location, for "where does this value come from".
    writer: HashMap<Loc, u64>,
    /// Mnemonic of the word at each address, so Run does not disassemble every step.
    names: HashMap<u32, (u32, &'static str)>,
}

impl Sim {
    fn new(prog: Program, source: &str, start_at_main: bool) -> Self {
        let mut cpu = Cpu::new(prog.mem.clone(), prog.text_end);
        if start_at_main && let Some(&main) = prog.symbols.get("main") {
            cpu.pc = main;
        }
        Sim {
            cpu,
            prog,
            source: source.lines().map(str::to_string).collect(),
            input: Cursor::new(Vec::new()),
            history: VecDeque::new(),
            state: State::Paused,
            resume: false,
            leaving_breakpoint: false,
            steps: 0,
            changed: Vec::new(),
            written: Vec::new(),
            writer: HashMap::new(),
            names: HashMap::new(),
        }
    }

    /// The history entry of step `n` (1-based), if it is still kept.
    fn snap(&self, n: u64) -> Option<&Snap> {
        let first = self.steps + 1 - self.history.len() as u64;
        self.history.get(n.checked_sub(first)? as usize)
    }

    fn label_at(&self, a: u32) -> Option<String> {
        self.prog.symbols.iter().filter(|(_, v)| **v == a).map(|(k, _)| k.clone()).min()
    }

    fn needs_input(&self) -> bool {
        let pc = self.cpu.pc;
        if pc >= self.prog.text_end || self.cpu.mem.word(pc) != 12 {
            return false;
        }
        let pending = &self.input.get_ref()[self.input.position() as usize..];
        match self.cpu.regs[2] {
            5..=8 => !pending.contains(&b'\n'),
            12 => pending.is_empty(),
            14 => self.cpu.regs[4] == 0 && pending.is_empty(),
            _ => false,
        }
    }

    fn regs_snapshot(&self) -> Vec<u32> {
        (0..REG_ROWS + 32).map(|k| reg_value(&self.cpu, k)).collect()
    }

    /// Runs one instruction; returns a message when the program stops.
    fn step(&mut self, out: &mut Vec<u8>) -> Option<String> {
        // Running past the last instruction ends the program; it is not a step to record.
        if self.cpu.pc == self.prog.text_end {
            self.state = State::Done;
            return Some("-- program is finished running (dropped off bottom) --".to_string());
        }
        let c = &self.cpu;
        let w = if c.pc < self.prog.text_end { c.mem.word(c.pc) } else { 0 };
        let name = match self.names.get(&c.pc) {
            Some(&(cw, m)) if cw == w => m,
            _ => {
                let m = mnemonic(w);
                self.names.insert(c.pc, (w, m));
                m
            }
        };
        // ponytail: provenance costs ~1.7× per step (2M steps/s); pool the per-step Vecs if Run feels slow
        let fl = flow_named(w, name, c);
        let mut snap = Snap {
            regs: c.regs,
            hi: c.hi,
            lo: c.lo,
            pc: c.pc,
            f: c.f,
            fcc: c.fcc,
            heap: c.heap,
            writes: Vec::new(),
            kind: fl.kind,
            reads: Vec::new(),
            wrote: Vec::new(),
            effects: Vec::new(),
        };
        let before = self.regs_snapshot();
        self.cpu.journal = Some(Vec::new());
        let r = self.cpu.step(&mut self.input, out);
        snap.writes = self.cpu.journal.take().unwrap_or_default();
        self.written = snap.writes.iter().map(|w| w.0 & !3).collect();
        self.written.sort_unstable();
        self.written.dedup();
        self.steps += 1;
        let after = self.regs_snapshot();
        self.changed = (0..after.len()).filter(|&k| before[k] != after[k] && k != PC).collect();
        // Provenance and effects.
        snap.reads = fl.reads.iter().map(|&l| (l, self.writer.get(&l).copied())).collect();
        if r.is_ok() {
            let mems = self.written.iter().map(|&a| Loc::Mem(a));
            let locs: Vec<Loc> = fl.writes.iter().copied().filter(|l| !matches!(l, Loc::Mem(_))).chain(mems).collect();
            snap.wrote = locs.into_iter().map(|l| (l, self.writer.insert(l, self.steps))).collect();
        }
        snap.effects = self
            .changed
            .iter()
            .filter_map(|&k| Some((reg_loc(k)?, before[k], after[k])))
            .collect();
        if snap.fcc != self.cpu.fcc {
            snap.effects.push((Loc::Fcc, snap.fcc as u32, self.cpu.fcc as u32));
        }
        for &wa in &self.written {
            let new = self.cpu.mem.word(wa);
            let mut old = new.to_le_bytes();
            for &(a, b) in snap.writes.iter().rev().filter(|w| w.0 & !3 == wa) {
                old[(a & 3) as usize] = b;
            }
            snap.effects.push((Loc::Mem(wa), u32::from_le_bytes(old), new));
        }
        self.history.push_back(snap);
        if self.history.len() > HISTORY {
            self.history.pop_front();
        }
        let msg = match r {
            Ok(None) => return None,
            Ok(Some(0)) => "-- program is finished running --".to_string(),
            Ok(Some(code)) => format!("-- program is finished running (exit code {code}) --"),
            Err(f) => {
                let line = self.prog.lines.get(&f.pc).map_or(String::new(), |l| format!(" line {l}"));
                format!("Error{line}: Runtime exception at 0x{:08x}: {}", f.pc, f.msg)
            }
        };
        self.state = State::Done;
        Some(msg)
    }

    fn backstep(&mut self) {
        let Some(s) = self.history.pop_back() else { return };
        let c = &mut self.cpu;
        (c.regs, c.hi, c.lo, c.pc, c.f, c.fcc, c.heap) = (s.regs, s.hi, s.lo, s.pc, s.f, s.fcc, s.heap);
        for &(a, b) in s.writes.iter().rev() {
            c.mem.set(a, b);
        }
        for &(l, prev) in &s.wrote {
            match prev {
                Some(n) => self.writer.insert(l, n),
                None => self.writer.remove(&l),
            };
        }
        self.steps -= 1;
        self.state = State::Paused;
        self.changed.clear();
        self.written = s.writes.iter().map(|w| w.0 & !3).collect();
    }

    /// The last executed step as the datapath shows it.
    /// The kept history as input for the pipeline timing.
    fn pipeline_code(&self) -> Vec<pipeline::Instr> {
        let next = |k: usize| self.history.get(k + 1).map_or(self.cpu.pc, |n| n.pc);
        let instr = |(k, h): (usize, &Snap)| pipeline::Instr {
            pc: h.pc,
            kind: h.kind,
            reads: h.reads.iter().map(|r| r.0).collect(),
            writes: h.wrote.iter().map(|r| r.0).collect(),
            next: next(k),
        };
        self.history.iter().enumerate().map(instr).collect()
    }

    fn datapath_view(&self) -> Option<datapath::View> {
        self.view_at(self.history.len().checked_sub(1)?)
    }

    /// What history entry `k` did, as the datapath shows it. The state after it is the next
    /// entry, or the CPU for the last one.
    fn view_at(&self, k: usize) -> Option<datapath::View> {
        let s = self.history.get(k)?;
        let c = &self.cpu;
        let (regs, f, hi, lo, next) = match self.history.get(k + 1) {
            Some(n) => (n.regs, n.f, n.hi, n.lo, n.pc),
            None => (c.regs, c.f, c.hi, c.lo, c.pc),
        };
        let w = c.mem.word(s.pc);
        let (a, b) = (s.regs[(w >> 21) as usize & 31], s.regs[(w >> 16) as usize & 31]);
        let wb = s.wrote.iter().find_map(|&(l, _)| match l {
            Loc::Reg(r) => Some((r, regs[r as usize])),
            _ => None,
        });
        let ea = a.wrapping_add(w as u16 as i16 as i32 as u32);
        let alu = match s.kind {
            Kind::Load | Kind::Store => Some(ea),
            Kind::Alu | Kind::Shift | Kind::Imm | Kind::Lui => wb.map(|x| x.1),
            Kind::Branch => Some(a.wrapping_sub(b)),
            _ => None,
        };
        let rt = (w >> 16) as usize & 31;
        let first_f = s.wrote.iter().find_map(|&(l, _)| if let Loc::F(r) = l { Some(f[r as usize]) } else { None });
        let mem = match s.kind {
            Kind::Load => wb.map(|x| x.1).or(first_f),
            Kind::Store if s.reads.iter().any(|r| matches!(r.0, Loc::F(_))) => Some(s.f[rt]),
            Kind::Store => Some(b),
            _ => None,
        };
        let flow = Flow {
            kind: s.kind,
            mnemonic: mnemonic(w),
            reads: s.reads.iter().map(|r| r.0).collect(),
            writes: s.wrote.iter().map(|r| r.0).collect(),
        };
        Some(datapath::View { pc: s.pc, w, flow, a, b, alu, mem, wb, next, hi, lo })
    }
}

fn loc_value(c: &Cpu, l: Loc) -> u32 {
    match l {
        Loc::Reg(r) => c.regs[r as usize],
        Loc::Hi => c.hi,
        Loc::Lo => c.lo,
        Loc::F(r) => c.f[r as usize],
        Loc::Fcc => c.fcc as u32,
        Loc::Mem(a) => c.mem.word(a),
    }
}

/// Small numbers in decimal, addresses and bit patterns in hex.
fn readable(v: u32) -> String {
    if (v as i32).unsigned_abs() < 100_000 { (v as i32).to_string() } else { format!("0x{v:08x}") }
}

/// Register table rows: 32 general registers, then pc, hi, lo; FP registers follow at 35.
const REG_ROWS: usize = 35;
const PC: usize = 32;

fn reg_value(c: &Cpu, k: usize) -> u32 {
    match k {
        0..32 => c.regs[k],
        32 => c.pc,
        33 => c.hi,
        34 => c.lo,
        _ => c.f[k - REG_ROWS],
    }
}

fn set_reg(c: &mut Cpu, k: usize, v: u32) {
    match k {
        0 => {}
        1..32 => c.regs[k] = v,
        32 => c.pc = v,
        33 => c.hi = v,
        34 => c.lo = v,
        _ => c.f[k - REG_ROWS] = v,
    }
}

// ---------------------------------------------------------------- app state

#[derive(Clone, Copy, PartialEq)]
enum Tab {
    Edit,
    Execute,
    Datapath,
    Pipeline,
}
#[derive(Clone, Copy, PartialEq)]
enum Bottom {
    Messages,
    RunIo,
    Trace,
}
#[derive(Clone, Copy, PartialEq)]
enum RegTab {
    Registers,
    Coproc1,
    Labels,
}

#[derive(Clone, Copy, PartialEq)]
enum Action {
    New,
    Open,
    Save,
    SaveAs,
    Assemble,
    Go,
    Step,
    Backstep,
    Pause,
    Stop,
    Reset,
}

/// What to do once the user has decided about unsaved changes.
#[derive(Clone)]
enum Pending {
    New,
    Open(Option<PathBuf>),
    Quit,
}

struct Msg {
    text: String,
    line: Option<usize>,
    error: bool,
}

struct Bitmap {
    open: bool,
    unit: u32,
    width: u32,
    height: u32,
    base: u32,
    texture: Option<egui::TextureHandle>,
}

struct App {
    path: Option<PathBuf>,
    source: String,
    dirty: bool,
    tab: Tab,
    bottom: Bottom,
    reg_tab: RegTab,
    messages: Vec<Msg>,
    run_io: String,
    input_line: String,
    sim: Option<Sim>,
    breakpoints: BTreeSet<u32>,
    speed: f64,
    budget: f64,
    last_tick: Instant,
    hex_addr: bool,
    hex_val: bool,
    ascii: bool,
    start_at_main: bool,
    data_base: u32,
    goto: String,
    label_filter: String,
    reg_edit: Option<(usize, String)>,
    shown_pc: u32,
    scroll_text_to: Option<u32>,
    window_title: String,
    /// Datapath animation: the step it shows and when it started.
    anim: (u64, Instant),
    /// A stage chosen by hand (stops the animation there).
    stage_pick: Option<usize>,
    /// Pipeline view: the cycle shown (None follows the newest instruction) and forwarding.
    pipe_cycle: Option<u64>,
    forwarding: bool,
    /// Location whose history is shown in the "where from" window.
    origin: Option<Loc>,
    jump_line: Option<usize>,
    error_lines: BTreeSet<usize>,
    bitmap: Bitmap,
    help: bool,
    help_tab: usize,
    help_filter: String,
    about: bool,
    confirm: Option<Pending>,
    allow_close: bool,
}

impl Default for App {
    fn default() -> Self {
        App {
            path: None,
            source: HELLO.to_string(),
            dirty: false,
            tab: Tab::Edit,
            bottom: Bottom::Messages,
            reg_tab: RegTab::Registers,
            messages: vec![Msg { text: "Ready. Press F3 to assemble.".into(), line: None, error: false }],
            run_io: String::new(),
            input_line: String::new(),
            sim: None,
            breakpoints: BTreeSet::new(),
            speed: MAX_SPEED,
            budget: 0.0,
            last_tick: Instant::now(),
            hex_addr: true,
            hex_val: true,
            ascii: false,
            start_at_main: false,
            data_base: DATA_BASE,
            goto: String::new(),
            label_filter: String::new(),
            reg_edit: None,
            shown_pc: 0,
            scroll_text_to: None,
            window_title: String::new(),
            anim: (0, Instant::now()),
            stage_pick: None,
            pipe_cycle: None,
            forwarding: true,
            origin: None,
            jump_line: None,
            error_lines: BTreeSet::new(),
            bitmap: Bitmap { open: false, unit: 8, width: 512, height: 256, base: DATA_BASE, texture: None },
            help: false,
            help_tab: 0,
            help_filter: String::new(),
            about: false,
            confirm: None,
            allow_close: false,
        }
    }
}

impl eframe::App for App {
    fn ui(&mut self, ui: &mut Ui, _frame: &mut eframe::Frame) {
        let ctx = ui.ctx().clone();
        let title = format!("{} — rmars", self.title());
        if title != self.window_title {
            ctx.send_viewport_cmd(egui::ViewportCommand::Title(title.clone()));
            self.window_title = title;
        }
        self.shortcuts(&ctx);
        self.handle_close_and_drop(&ctx);
        self.tick(&ctx);

        let bar = egui::Frame::new().fill(ui.visuals().window_fill).inner_margin(egui::Margin::symmetric(10, 6));
        egui::Panel::top("toolbar").frame(bar).show(ui, |ui| {
            egui::MenuBar::new().ui(ui, |ui| self.menu(ui));
            ui.add_space(4.0);
            self.toolbar(ui);
        });
        let side = egui::Frame::new().fill(ui.visuals().panel_fill).inner_margin(egui::Margin::same(10));
        egui::Panel::bottom("io").frame(side).resizable(true).default_size(200.0).show(ui, |ui| self.io_panel(ui));
        egui::Panel::right("registers").frame(side).resizable(true).default_size(360.0).show(ui, |ui| self.sidebar(ui));
        egui::CentralPanel::default().frame(side).show(ui, |ui| {
            ui.horizontal(|ui| {
                tab(ui, &mut self.tab, Tab::Edit, &format!("{} Edit", icon::PENCIL_SIMPLE));
                let has = self.sim.is_some();
                ui.add_enabled_ui(has, |ui| {
                    tab(ui, &mut self.tab, Tab::Execute, &format!("{} Execute", icon::CPU))
                        .on_disabled_hover_text("Assemble the program first (F3)");
                    tab(ui, &mut self.tab, Tab::Datapath, &format!("{} Datapath", icon::FLOW_ARROW))
                        .on_hover_text("Watch each step travel through the CPU")
                        .on_disabled_hover_text("Assemble the program first (F3)");
                    tab(ui, &mut self.tab, Tab::Pipeline, &format!("{} Pipeline", icon::ROWS))
                        .on_hover_text("The same program on a 5-stage pipeline: overlap, stalls, forwarding, flushes")
                        .on_disabled_hover_text("Assemble the program first (F3)");
                });
            });
            ui.add_space(6.0);
            match self.tab {
                Tab::Edit => self.editor(ui),
                Tab::Execute => self.execute(ui),
                Tab::Datapath => self.datapath(ui),
                Tab::Pipeline => self.pipeline(ui),
            }
        });

        self.bitmap_window(&ctx);
        self.origin_window(&ctx);
        self.help_window(&ctx);
        self.about_window(&ctx);
        self.confirm_dialog(&ctx);
    }
}

impl App {
    fn title(&self) -> String {
        let name = self.path.as_ref().and_then(|p| p.file_name()).map_or("untitled.asm".into(), |n| n.to_string_lossy().into_owned());
        format!("{name}{}", if self.dirty { " •" } else { "" })
    }

    fn state(&self) -> Option<State> {
        self.sim.as_ref().map(|s| s.state)
    }

    fn enabled(&self, a: Action) -> bool {
        let st = self.state();
        let running = st == Some(State::Running);
        match a {
            Action::Assemble | Action::New | Action::Open => !running,
            Action::Save | Action::SaveAs => true,
            Action::Go | Action::Step => st == Some(State::Paused),
            Action::Backstep => !running && self.sim.as_ref().is_some_and(|s| !s.history.is_empty()),
            Action::Pause => running,
            Action::Stop => matches!(st, Some(State::Running | State::Paused | State::Input)),
            Action::Reset => self.sim.is_some() && !running,
        }
    }

    fn msg(&mut self, text: impl Into<String>) {
        self.messages.push(Msg { text: text.into(), line: None, error: false });
    }

    fn act(&mut self, a: Action) {
        if !self.enabled(a) {
            return;
        }
        match a {
            Action::New => self.guard(Pending::New),
            Action::Open => self.guard(Pending::Open(None)),
            Action::Save => {
                self.save(false);
            }
            Action::SaveAs => {
                self.save(true);
            }
            Action::Assemble => self.assemble(),
            Action::Go => {
                let s = self.sim.as_mut().unwrap();
                s.state = State::Running;
                s.leaving_breakpoint = true;
                self.budget = 0.0;
                self.last_tick = Instant::now();
                self.bottom = Bottom::RunIo;
            }
            Action::Step => {
                let s = self.sim.as_mut().unwrap();
                if s.needs_input() {
                    s.state = State::Input;
                    s.resume = false;
                    self.bottom = Bottom::RunIo;
                } else {
                    self.run_steps(1);
                }
            }
            Action::Backstep => {
                if let Some(s) = &mut self.sim {
                    s.backstep();
                }
            }
            Action::Pause => {
                self.sim.as_mut().unwrap().state = State::Paused;
                self.msg("Execution paused.");
            }
            Action::Stop => {
                self.sim.as_mut().unwrap().state = State::Done;
                self.msg("Execution terminated by the user. Reset (F12) to run again.");
            }
            Action::Reset => {
                let s = self.sim.take().unwrap();
                self.sim = Some(Sim::new(s.prog, &s.source.join("\n"), self.start_at_main));
                self.run_io.clear();
                self.msg("Reset: memory and registers restored.");
            }
        }
    }

    /// Runs up to `n` steps (stopping at breakpoints, input and the end), printing output.
    fn run_steps(&mut self, n: u64) {
        let Some(s) = &mut self.sim else { return };
        let mut out = Vec::new();
        let deadline = Instant::now() + Duration::from_millis(15);
        let mut msg = None;
        for k in 0..n {
            if s.needs_input() {
                s.resume = s.state == State::Running;
                s.state = State::Input;
                self.bottom = Bottom::RunIo;
                break;
            }
            if s.state == State::Running && !s.leaving_breakpoint && self.breakpoints.contains(&s.cpu.pc) {
                s.state = State::Paused;
                msg = Some(format!("Stopped at breakpoint 0x{:08x}.", s.cpu.pc));
                break;
            }
            s.leaving_breakpoint = false;
            if let Some(m) = s.step(&mut out) {
                msg = Some(m);
                break;
            }
            if k % 1024 == 1023 && Instant::now() > deadline {
                break;
            }
        }
        self.run_io.push_str(&String::from_utf8_lossy(&out));
        if self.run_io.len() > RUN_IO_LIMIT {
            let cut = self.run_io.len() - RUN_IO_LIMIT;
            let cut = (cut..self.run_io.len()).find(|&i| self.run_io.is_char_boundary(i)).unwrap_or(0);
            self.run_io.drain(..cut);
        }
        if let Some(m) = msg {
            let error = m.starts_with("Error");
            if !m.starts_with("Stopped") {
                self.run_io.push_str(&format!("\n{m}\n")); // termination, as MARS prints it
            }
            self.messages.push(Msg { text: m, line: None, error });
        }
    }

    /// Advances a running program according to the speed slider.
    fn tick(&mut self, ctx: &egui::Context) {
        if self.state() != Some(State::Running) {
            return;
        }
        let now = Instant::now();
        let dt = now.duration_since(self.last_tick).as_secs_f64();
        self.last_tick = now;
        let n = if self.speed >= MAX_SPEED {
            u64::MAX
        } else {
            self.budget = (self.budget + dt * self.speed).min(self.speed.max(1.0));
            let n = self.budget.floor();
            self.budget -= n;
            n as u64
        };
        if n > 0 {
            self.run_steps(n);
        }
        ctx.request_repaint();
    }

    fn submit_input(&mut self) {
        let line = std::mem::take(&mut self.input_line);
        self.run_io.push_str(&line);
        self.run_io.push('\n');
        let Some(s) = &mut self.sim else { return };
        s.input.get_mut().extend_from_slice(line.as_bytes());
        s.input.get_mut().push(b'\n');
        if s.state == State::Input {
            if s.resume {
                s.state = State::Running;
                self.last_tick = Instant::now();
            } else {
                s.state = State::Paused;
                self.run_steps(1);
            }
        }
    }

    fn assemble(&mut self) {
        self.messages.clear();
        self.error_lines.clear();
        let name = self.title().trim_end_matches(" •").to_string();
        match asm::assemble(&self.source, &name) {
            Ok(p) => {
                self.msg(format!("Assemble: {name} assembled successfully ({} instructions).", (p.text_end - TEXT_BASE) / 4));
                let text_end = p.text_end;
                self.breakpoints.retain(|&a| a < text_end);
                self.sim = Some(Sim::new(p, &self.source, self.start_at_main));
                self.run_io.clear();
                self.tab = Tab::Execute;
                self.shown_pc = 0;
            }
            Err(errors) => {
                for e in errors {
                    let line = e.split(" line ").nth(1).and_then(|r| r.split(':').next()).and_then(|n| n.parse().ok());
                    if let Some(l) = line {
                        self.error_lines.insert(l);
                    }
                    self.messages.push(Msg { text: e, line, error: true });
                }
                self.messages.push(Msg {
                    text: "Assemble: operation completed with errors. Click an error to jump to its line.".into(),
                    line: None,
                    error: true,
                });
                self.sim = None;
                self.tab = Tab::Edit;
                self.bottom = Bottom::Messages;
            }
        }
    }

    // ---------------------------------------------------------- files

    fn guard(&mut self, p: Pending) {
        if self.dirty {
            self.confirm = Some(p);
        } else {
            self.proceed(p);
        }
    }

    fn proceed(&mut self, p: Pending) {
        match p {
            Pending::New => {
                self.path = None;
                self.source = "        .data\n\n        .text\nmain:\n        \n        li   $v0, 10\n        syscall\n".into();
                self.after_load();
            }
            Pending::Open(path) => {
                let path = path.or_else(|| rfd::FileDialog::new().add_filter("MIPS assembly", &["asm", "s"]).pick_file());
                let Some(path) = path else { return };
                match asm::read_source(&path) {
                    Ok(s) => {
                        self.source = s.replace("\r\n", "\n").replace('\t', "        ");
                        self.path = Some(path);
                        self.after_load();
                    }
                    Err(e) => self.messages.push(Msg { text: format!("Cannot open {}: {e}", path.display()), line: None, error: true }),
                }
            }
            Pending::Quit => {
                self.allow_close = true;
                self.dirty = false;
            }
        }
    }

    fn after_load(&mut self) {
        self.dirty = false;
        self.sim = None;
        self.tab = Tab::Edit;
        self.breakpoints.clear();
        self.error_lines.clear();
        self.messages.clear();
        let t = self.title();
        self.msg(format!("Opened {t}."));
    }

    fn save(&mut self, ask: bool) -> bool {
        let path = match (&self.path, ask) {
            (Some(p), false) => Some(p.clone()),
            _ => rfd::FileDialog::new().add_filter("MIPS assembly", &["asm", "s"]).set_file_name("program.asm").save_file(),
        };
        let Some(path) = path else { return false };
        match std::fs::write(&path, &self.source) {
            Ok(()) => {
                self.path = Some(path);
                self.dirty = false;
                let t = self.title();
                self.msg(format!("Saved {t}."));
                true
            }
            Err(e) => {
                self.messages.push(Msg { text: format!("Cannot save {}: {e}", path.display()), line: None, error: true });
                false
            }
        }
    }

    fn handle_close_and_drop(&mut self, ctx: &egui::Context) {
        if ctx.input(|i| i.viewport().close_requested()) && self.dirty && !self.allow_close {
            ctx.send_viewport_cmd(egui::ViewportCommand::CancelClose);
            self.confirm = Some(Pending::Quit);
        }
        if self.allow_close && self.confirm.is_none() {
            ctx.send_viewport_cmd(egui::ViewportCommand::Close);
        }
        let dropped = ctx.input(|i| i.raw.dropped_files.first().map(|f| f.path().to_path_buf()));
        if let Some(p) = dropped {
            self.guard(Pending::Open(Some(p)));
        }
    }

    fn confirm_dialog(&mut self, ctx: &egui::Context) {
        let Some(p) = self.confirm.clone() else { return };
        let mut choice = None;
        egui::Modal::new(egui::Id::unique("confirm")).show(ctx, |ui| {
            ui.heading("Unsaved changes");
            ui.label(format!("{} has changes that are not saved.", self.title().trim_end_matches(" •")));
            ui.add_space(8.0);
            ui.horizontal(|ui| {
                if ui.button("Save").clicked() {
                    choice = Some(1);
                }
                if ui.button("Discard").clicked() {
                    choice = Some(2);
                }
                if ui.button("Cancel").clicked() {
                    choice = Some(0);
                }
            });
        });
        match choice {
            Some(1) => {
                self.confirm = None;
                if self.save(false) {
                    self.proceed(p);
                }
            }
            Some(2) => {
                self.confirm = None;
                self.proceed(p);
            }
            Some(_) => {
                self.confirm = None;
                self.allow_close = false;
            }
            None => {}
        }
    }

    // ---------------------------------------------------------- menus and toolbar

    fn shortcuts(&mut self, ctx: &egui::Context) {
        let keys = [
            (Modifiers::NONE, Key::F3, Action::Assemble),
            (Modifiers::NONE, Key::F5, Action::Go),
            (Modifiers::NONE, Key::F7, Action::Step),
            (Modifiers::NONE, Key::F8, Action::Backstep),
            (Modifiers::NONE, Key::F9, Action::Pause),
            (Modifiers::NONE, Key::F11, Action::Stop),
            (Modifiers::NONE, Key::F12, Action::Reset),
            (Modifiers::COMMAND | Modifiers::SHIFT, Key::S, Action::SaveAs),
            (Modifiers::COMMAND, Key::S, Action::Save),
            (Modifiers::COMMAND, Key::O, Action::Open),
            (Modifiers::COMMAND, Key::N, Action::New),
        ];
        for (m, k, a) in keys {
            if ctx.input_mut(|i| i.consume_shortcut(&KeyboardShortcut::new(m, k))) {
                self.act(a);
            }
        }
    }

    fn menu(&mut self, ui: &mut Ui) {
        let item = |app: &mut App, ui: &mut Ui, label: &str, key: &str, a: Action| {
            if ui.add_enabled(app.enabled(a), egui::Button::new(label).shortcut_text(key)).clicked() {
                app.act(a);
                ui.close();
            }
        };
        ui.menu_button("File", |ui| {
            item(self, ui, "New", "⌘N", Action::New);
            item(self, ui, "Open…", "⌘O", Action::Open);
            item(self, ui, "Save", "⌘S", Action::Save);
            item(self, ui, "Save As…", "⇧⌘S", Action::SaveAs);
            ui.separator();
            if ui.button("Quit").clicked() {
                ui.ctx().send_viewport_cmd(egui::ViewportCommand::Close);
            }
        });
        ui.menu_button("Run", |ui| {
            item(self, ui, "Assemble", "F3", Action::Assemble);
            item(self, ui, "Go", "F5", Action::Go);
            item(self, ui, "Step", "F7", Action::Step);
            item(self, ui, "Backstep", "F8", Action::Backstep);
            item(self, ui, "Pause", "F9", Action::Pause);
            item(self, ui, "Stop", "F11", Action::Stop);
            item(self, ui, "Reset", "F12", Action::Reset);
            ui.separator();
            if ui.add_enabled(!self.breakpoints.is_empty(), egui::Button::new("Clear all breakpoints")).clicked() {
                self.breakpoints.clear();
                ui.close();
            }
        });
        ui.menu_button("Settings", |ui| {
            ui.checkbox(&mut self.hex_addr, "Show addresses in hexadecimal");
            ui.checkbox(&mut self.hex_val, "Show values in hexadecimal");
            ui.checkbox(&mut self.ascii, "Show memory as ASCII");
            ui.checkbox(&mut self.start_at_main, "Start execution at label main")
                .on_hover_text("Otherwise execution starts at the first instruction, as in MARS. Applies on the next assemble or reset.");
            ui.separator();
            let mut pref = ui.ctx().options(|o| o.theme_preference);
            ui.horizontal(|ui| {
                ui.label("Theme");
                for (p, name) in [(egui::ThemePreference::System, "System"), (egui::ThemePreference::Light, "Light"), (egui::ThemePreference::Dark, "Dark")] {
                    ui.selectable_value(&mut pref, p, name);
                }
            });
            ui.ctx().set_theme(pref);
        });
        ui.menu_button("Tools", |ui| {
            if ui.button(format!("{} Bitmap Display", icon::MONITOR)).clicked() {
                self.bitmap.open = true;
                ui.close();
            }
        });
        ui.menu_button("Help", |ui| {
            if ui.button(format!("{} Help", icon::QUESTION)).clicked() {
                self.help = true;
                ui.close();
            }
            if ui.button(format!("{} About rmars", icon::INFO)).clicked() {
                self.about = true;
                ui.close();
            }
        });
    }

    fn toolbar(&mut self, ui: &mut Ui) {
        ui.horizontal(|ui| {
            for (glyph, tip, a) in [
                (icon::FILE_PLUS, "New file (⌘N)", Action::New),
                (icon::FOLDER_OPEN, "Open a file (⌘O)", Action::Open),
                (icon::FLOPPY_DISK, "Save (⌘S)", Action::Save),
            ] {
                let b = egui::Button::new(RichText::new(glyph).size(17.0)).frame(false);
                if ui.add_enabled(self.enabled(a), b).on_hover_text(tip).clicked() {
                    self.act(a);
                }
            }
            ui.separator();
            let assemble = egui::Button::new(RichText::new(format!("{}  Assemble", icon::HAMMER)).color(Color32::WHITE).strong())
                .fill(ACCENT);
            if ui
                .add_enabled(self.enabled(Action::Assemble), assemble)
                .on_hover_text("Assemble (F3): check the syntax and load the program into memory")
                .clicked()
            {
                self.act(Action::Assemble);
            }
            ui.add_space(6.0);
            let controls = [
                (icon::PLAY, "Run", "Run (F5): until exit, a breakpoint or input", Action::Go),
                (icon::ARROW_LINE_RIGHT, "Step", "Step (F7): run one instruction", Action::Step),
                (icon::ARROW_LINE_LEFT, "Back", "Step back (F8): undo the last instruction, memory included", Action::Backstep),
                (icon::PAUSE, "Pause", "Pause (F9): stop running and keep the state; Run resumes", Action::Pause),
                (icon::STOP, "Stop", "Stop (F11): end the run", Action::Stop),
                (icon::ARROW_COUNTER_CLOCKWISE, "Reset", "Reset (F12): reload memory and registers", Action::Reset),
            ];
            for (glyph, label, tip, a) in controls {
                let b = egui::Button::new(format!("{glyph} {label}"));
                if ui.add_enabled(self.enabled(a), b).on_hover_text(tip).on_disabled_hover_text(tip).clicked() {
                    self.act(a);
                }
            }
            ui.separator();
            ui.label(RichText::new(icon::GAUGE).size(16.0))
                .on_hover_text("Run speed: instructions per second. Slow speeds let you watch the highlight move.");
            ui.spacing_mut().slider_width = 110.0;
            ui.add(
                egui::Slider::new(&mut self.speed, 1.0..=MAX_SPEED)
                    .logarithmic(true)
                    .custom_formatter(|v, _| if v >= MAX_SPEED { "max".into() } else { format!("{v:.0}/s") }),
            );
            ui.with_layout(egui::Layout::right_to_left(Align::Center), |ui| {
                let (text, color) = match &self.sim {
                    None => ("Not assembled".to_string(), ui.visuals().weak_text_color()),
                    Some(s) => {
                        let (st, c) = match s.state {
                            State::Paused if s.steps == 0 => ("Ready", Color32::from_rgb(90, 160, 230)),
                            State::Paused => ("Paused", Color32::from_rgb(90, 160, 230)),
                            State::Running => ("Running", Color32::from_rgb(70, 180, 100)),
                            State::Input => ("Waiting for input", Color32::from_rgb(230, 160, 50)),
                            State::Done => ("Finished", ui.visuals().weak_text_color()),
                        };
                        (format!("{st}  ·  {} steps  ·  pc 0x{:08x}", s.steps, s.cpu.pc), c)
                    }
                };
                egui::Frame::new()
                    .fill(color.gamma_multiply(0.15))
                    .corner_radius(12)
                    .inner_margin(egui::Margin::symmetric(10, 3))
                    .show(ui, |ui| {
                        ui.label(RichText::new(text).color(color));
                        let (dot, _) = ui.allocate_exact_size(vec2(8.0, 8.0), egui::Sense::hover());
                        ui.painter().circle_filled(dot.center(), 4.0, color);
                    });
            });
        });
    }

    // ---------------------------------------------------------- edit view

    fn editor(&mut self, ui: &mut Ui) {
        let font = FontId::monospace(14.0);
        let row_h = ui.fonts_mut(|f| f.row_height(&font));
        let lines = self.source.lines().count().max(1) + usize::from(self.source.ends_with('\n'));
        let id = egui::Id::unique("editor");
        let mut scroll = egui::ScrollArea::both().auto_shrink(false);
        if let Some(l) = self.jump_line.take() {
            if let Some(mut st) = egui::TextEdit::load_state(ui.ctx(), id) {
                let idx: usize = self.source.split_inclusive('\n').take(l - 1).map(|s| s.chars().count()).sum();
                let c = egui::text::CCursor::new(idx);
                st.cursor.set_char_range(Some(egui::text::CCursorRange::one(c)));
                st.store(ui.ctx(), id);
            }
            ui.memory_mut(|m| m.request_focus(id));
            scroll = scroll.vertical_scroll_offset(((l as f32 - 5.0) * row_h).max(0.0));
        }
        scroll.show(ui, |ui| {
            ui.horizontal_top(|ui| {
                let mut nums = LayoutJob::default();
                for n in 1..=lines {
                    let color = if self.error_lines.contains(&n) { Color32::from_rgb(230, 70, 70) } else { ui.visuals().weak_text_color() };
                    nums.append(&format!("{n:>4}\n"), 0.0, TextFormat::simple(font.clone(), color));
                }
                ui.label(nums);
                let dark = ui.visuals().dark_mode;
                let mut layouter = |ui: &Ui, buf: &dyn egui::TextBuffer, _wrap: f32| {
                    let job = highlight(buf.as_str(), &font, dark);
                    ui.fonts_mut(|f| f.layout_job(job))
                };
                let out = egui::TextEdit::multiline(&mut self.source)
                    .id(id)
                    .code_editor()
                    .frame(egui::Frame::NONE)
                    .margin(egui::Margin::ZERO)
                    .desired_width(f32::INFINITY)
                    .desired_rows(40)
                    .lock_focus(true)
                    .layouter(&mut layouter)
                    .show(ui);
                if out.response.changed() {
                    self.dirty = true;
                }
            });
        });
    }

    // ---------------------------------------------------------- execute view

    fn execute(&mut self, ui: &mut Ui) {
        if self.sim.is_none() {
            ui.label("Assemble the program first (F3).");
            return;
        }
        let h = ui.available_height();
        egui::Panel::top("text_segment")
            .frame(egui::Frame::NONE)
            .resizable(true)
            .default_size(h * 0.5)
            .show(ui, |ui| {
                section(ui, "Text Segment", "The assembled program. Click the dot column to set a breakpoint: Run stops before that instruction. The highlighted row runs next.");
                self.text_segment(ui);
            });
        egui::CentralPanel::default().frame(egui::Frame::NONE).show(ui, |ui| {
            ui.add_space(6.0);
            self.data_segment(ui);
        });
    }

    fn text_segment(&mut self, ui: &mut Ui) {
        let s = self.sim.as_ref().unwrap();
        let rows = ((s.prog.text_end - TEXT_BASE) / 4) as usize;
        let pc = s.cpu.pc;
        ui.style_mut().wrap_mode = Some(egui::TextWrapMode::Truncate);
        let mut table = TableBuilder::new(ui)
            .id_salt("text")
            .striped(true)
            .resizable(true)
            .auto_shrink(false)
            .column(Column::exact(24.0))
            .column(Column::initial(92.0))
            .column(Column::initial(92.0))
            .column(Column::initial(210.0).clip(true))
            .column(Column::remainder().clip(true));
        let target = self.scroll_text_to.take().or((pc != self.shown_pc).then_some(pc));
        if let Some(a) = target.filter(|a| (TEXT_BASE..s.prog.text_end).contains(a)) {
            table = table.scroll_to_row(((a - TEXT_BASE) / 4) as usize, Some(Align::Center));
        }
        self.shown_pc = pc;
        let mut toggle = None;
        let (hex_addr, hex_val) = (self.hex_addr, self.hex_val);
        table
            .header(22.0, |mut h| {
                for t in ["", "Address", "Code", "Basic", "Source"] {
                    h.col(|ui| {
                        ui.label(RichText::new(t).small().strong());
                    });
                }
            })
            .body(|body| {
                body.rows(20.0, rows, |mut row| {
                    let a = TEXT_BASE + 4 * row.index() as u32;
                    let w = s.cpu.mem.word(a);
                    row.set_selected(a == pc);
                    row.col(|ui| {
                        let on = self.breakpoints.contains(&a);
                        let (rect, r) = ui.allocate_exact_size(vec2(16.0, 16.0), egui::Sense::click());
                        let c = rect.center();
                        if on {
                            ui.painter().circle_filled(c, 5.5, Color32::from_rgb(225, 60, 60));
                        } else {
                            let alpha = if r.hovered() { 1.0 } else { 0.18 };
                            let red = Color32::from_rgb(225, 60, 60).gamma_multiply(alpha);
                            ui.painter().circle_stroke(c, 5.0, egui::Stroke::new(1.5, red));
                        }
                        if r.on_hover_text(if on { "Remove breakpoint" } else { "Set breakpoint" }).clicked() {
                            toggle = Some(a);
                        }
                    });
                    row.col(|ui| {
                        ui.monospace(fmt_addr(a, hex_addr));
                    });
                    row.col(|ui| {
                        ui.label(RichText::new(fmt_val(w, hex_val)).monospace().weak());
                    });
                    row.col(|ui| {
                        let basic = disasm(w, a);
                        let r = ui.add(egui::Label::new(RichText::new(&basic).monospace()).sense(egui::Sense::hover()));
                        let m = basic.split_whitespace().next().unwrap_or("");
                        if a == pc {
                            r.on_hover_text(live(w, a, &s.cpu, &|t| s.label_at(t)));
                        } else if let Some((_, d)) = INSTRUCTIONS.iter().find(|(syn, _)| syn.split_whitespace().next() == Some(m)) {
                            r.on_hover_text(*d);
                        }
                    });
                    row.col(|ui| {
                        let line = s.prog.lines.get(&a).copied();
                        let first = line.is_some() && (a == TEXT_BASE || s.prog.lines.get(&(a - 4)) != line.as_ref());
                        if let (true, Some(l)) = (first, line) {
                            let text = s.source.get(l - 1).map_or("", |t| t.trim());
                            ui.label(RichText::new(format!("{l:>4}  {text}")).monospace().weak());
                        }
                    });
                });
            });
        if let Some(a) = toggle
            && !self.breakpoints.remove(&a)
        {
            self.breakpoints.insert(a);
        }
    }

    fn data_segment(&mut self, ui: &mut Ui) {
        let (gp, sp) = {
            let c = &self.sim.as_ref().unwrap().cpu;
            (c.regs[28], c.regs[29])
        };
        ui.horizontal(|ui| {
            section(ui, "Data Segment", "Memory, 8 words per row. Words written by the last instruction are highlighted.");
            ui.add_space(12.0);
            let bases = [
                (".data", DATA_BASE),
                (".extern", 0x1000_0000),
                ("heap", 0x1004_0000),
                ("$gp", gp & !31),
                ("$sp", sp & !31),
                (".text", TEXT_BASE),
                ("MMIO", 0xffff_0000),
            ];
            let current = bases.iter().find(|b| b.1 == self.data_base).map_or("custom".to_string(), |b| b.0.to_string());
            egui::ComboBox::from_id_salt("base").selected_text(current).show_ui(ui, |ui| {
                for (name, b) in bases {
                    ui.selectable_value(&mut self.data_base, b, format!("{name}  (0x{b:08x})"));
                }
            });
            let r = ui.add(
                egui::TextEdit::singleline(&mut self.goto)
                    .hint_text("go to address")
                    .desired_width(110.0)
                    .return_key(None),
            );
            if enter(ui, &r) {
                match parse_num(&self.goto) {
                    Some(a) => self.data_base = a & !31,
                    None => self.msg(format!("\"{}\" is not an address", self.goto)),
                }
            }
            ui.checkbox(&mut self.hex_val, "Hex");
            ui.checkbox(&mut self.ascii, "ASCII");
        });
        ui.add_space(4.0);
        let s = self.sim.as_ref().unwrap();
        let base = self.data_base;
        let rows = DATA_ROWS.min(((u32::MAX - base) / 32) as usize + 1);
        let (hex_addr, hex_val, ascii) = (self.hex_addr, self.hex_val, self.ascii);
        let highlight = ACCENT.gamma_multiply(0.35);
        let mut open_origin = None;
        ui.style_mut().wrap_mode = Some(egui::TextWrapMode::Truncate);
        TableBuilder::new(ui)
            .id_salt(("data", base))
            .striped(true)
            .auto_shrink(false)
            .column(Column::exact(96.0))
            .columns(Column::exact(88.0), 8)
            .header(22.0, |mut h| {
                h.col(|ui| {
                    ui.label(RichText::new("Address").small().strong());
                });
                for k in 0..8 {
                    h.col(|ui| {
                        ui.label(RichText::new(format!("+{:x}", k * 4)).small().strong());
                    });
                }
            })
            .body(|body| {
                body.rows(20.0, rows, |mut row| {
                    let a = base + 32 * row.index() as u32;
                    row.col(|ui| {
                        ui.label(RichText::new(fmt_addr(a, hex_addr)).monospace().weak());
                    });
                    for k in 0..8 {
                        let wa = a + 4 * k;
                        row.col(|ui| {
                            if s.written.contains(&wa) {
                                ui.painter().rect_filled(ui.max_rect().expand(1.0), 3.0, highlight);
                            }
                            let text = if ascii {
                                (0..4).map(|b| printable(s.cpu.mem.get(wa + b))).collect()
                            } else {
                                fmt_val(s.cpu.mem.word(wa), hex_val)
                            };
                            let r = ui.add(egui::Label::new(RichText::new(text).monospace()).sense(egui::Sense::click()));
                            if s.writer.contains_key(&Loc::Mem(wa))
                                && r.on_hover_text(format!("{}\nClick: where it comes from", origin_line(s, Loc::Mem(wa)))).clicked() {
                                    open_origin = Some(Loc::Mem(wa));
                                }
                        });
                    }
                });
            });
        if open_origin.is_some() {
            self.origin = open_origin;
        }
    }

    fn labels(&mut self, ui: &mut Ui) {
        ui.add(
            egui::TextEdit::singleline(&mut self.label_filter)
                .hint_text(format!("{} Filter labels", icon::MAGNIFYING_GLASS))
                .desired_width(f32::INFINITY),
        );
        ui.add_space(4.0);
        let Some(s) = self.sim.as_ref() else {
            ui.label(RichText::new("Labels appear after assembling.").weak());
            return;
        };
        let filter = self.label_filter.to_lowercase();
        let mut labels: Vec<(&String, &u32)> = s.prog.symbols.iter().filter(|(n, _)| n.to_lowercase().contains(&filter)).collect();
        labels.sort_by_key(|(n, a)| (**a, n.as_str()));
        let text_end = s.prog.text_end;
        let mut go = None;
        TableBuilder::new(ui)
            .id_salt("labels")
            .striped(true)
            .auto_shrink(false)
            .column(Column::remainder())
            .column(Column::exact(96.0))
            .header(22.0, |mut h| {
                h.col(|ui| {
                    ui.label(RichText::new("Label").small().strong());
                });
                h.col(|ui| {
                    ui.label(RichText::new("Address").small().strong());
                });
            })
            .body(|body| {
                body.rows(20.0, labels.len(), |mut row| {
                    let (name, &a) = labels[row.index()];
                    row.col(|ui| {
                        if ui.link(name.as_str()).on_hover_text("Show in the Execute tab").clicked() {
                            go = Some(a);
                        }
                    });
                    row.col(|ui| {
                        ui.monospace(fmt_addr(a, self.hex_addr));
                    });
                });
            });
        if let Some(a) = go {
            self.tab = Tab::Execute;
            if (TEXT_BASE..text_end).contains(&a) {
                self.scroll_text_to = Some(a);
            } else {
                self.data_base = a & !31;
            }
        }
    }

    // ---------------------------------------------------------- sidebar: registers, FPU, labels

    fn sidebar(&mut self, ui: &mut Ui) {
        ui.horizontal(|ui| {
            tab(ui, &mut self.reg_tab, RegTab::Registers, "Registers");
            tab(ui, &mut self.reg_tab, RegTab::Coproc1, "FPU");
            tab(ui, &mut self.reg_tab, RegTab::Labels, "Labels");
        });
        ui.add_space(6.0);
        match self.reg_tab {
            RegTab::Labels => self.labels(ui),
            RegTab::Registers => self.registers(ui),
            RegTab::Coproc1 => self.fpu(ui),
        }
    }

    fn registers(&mut self, ui: &mut Ui) {
        let Some(s) = &mut self.sim else {
            ui.label(RichText::new("Registers appear after assembling.").weak());
            return;
        };
        let editable = s.state != State::Running;
        let hex = self.hex_val;
        let changed_bg = ACCENT.gamma_multiply(0.3);
        let last = s.history.back();
        let read: Vec<usize> = last.map_or(Vec::new(), |l| {
            l.reads.iter().filter_map(|r| (0..REG_ROWS).find(|&k| reg_loc(k) == Some(r.0))).collect()
        });
        let old = |k: usize| last.and_then(|l| l.effects.iter().find(|e| Some(e.0) == reg_loc(k)).map(|e| e.1));
        let sep = ui.visuals().widgets.noninteractive.bg_stroke;
        ui.horizontal(|ui| {
            let weak = ui.visuals().weak_text_color();
            let (r, _) = ui.allocate_exact_size(vec2(10.0, 10.0), egui::Sense::hover());
            ui.painter().rect_filled(r, 2.0, changed_bg);
            ui.label(RichText::new("written").small().color(weak));
            let (r, _) = ui.allocate_exact_size(vec2(10.0, 10.0), egui::Sense::hover());
            ui.painter().rect_stroke(r, 2.0, egui::Stroke::new(1.0, ACCENT), egui::StrokeKind::Inside);
            ui.label(RichText::new("read by the last instruction").small().color(weak));
        });
        let mut commit = None;
        let mut start_edit = None;
        let mut open_origin = None;
        ui.style_mut().wrap_mode = Some(egui::TextWrapMode::Truncate);
        TableBuilder::new(ui)
            .id_salt("regs")
            .striped(true)
            .auto_shrink(false)
            .column(Column::exact(54.0))
            .column(Column::exact(26.0))
            .column(Column::exact(100.0))
            .column(Column::remainder().at_least(80.0))
            .header(22.0, |mut h| {
                for t in ["Name", "Nr", "Value", "Decimal"] {
                    h.col(|ui| {
                        ui.label(RichText::new(t).small().strong());
                    });
                }
            })
            .body(|body| {
                body.rows(20.0, REG_ROWS, |mut row| {
                    let k = row.index();
                    let v = reg_value(&s.cpu, k);
                    let changed = s.changed.contains(&k);
                    let was_read = read.contains(&k);
                    let group_start = [1, 2, 4, 8, 16, 24, 26, 28, 32].contains(&k);
                    let paint = |ui: &mut Ui| {
                        let r = ui.max_rect().expand(1.0);
                        if changed {
                            ui.painter().rect_filled(r, 0.0, changed_bg);
                        } else if was_read {
                            let accent = egui::Stroke::new(1.0, ACCENT.gamma_multiply(0.8));
                            ui.painter().hline(r.x_range(), r.top() + 1.0, accent);
                            ui.painter().hline(r.x_range(), r.bottom() - 1.0, accent);
                        }
                        if group_start {
                            ui.painter().hline(r.x_range(), r.top(), sep);
                        }
                    };
                    let name = match k {
                        0..32 => format!("${}", REG_NAMES[k]),
                        32 => "pc".into(),
                        33 => "hi".into(),
                        _ => "lo".into(),
                    };
                    row.col(|ui| {
                        paint(ui);
                        let r = ui.label(RichText::new(&name).monospace().color(ACCENT));
                        r.on_hover_text(match k {
                            0 => "always 0",
                            1 => "assembler temporary, used by pseudo-instructions",
                            2 | 3 => "function results, syscall number in $v0",
                            4..=7 => "function arguments",
                            8..=15 | 24 | 25 => "temporary, not saved across calls",
                            16..=23 => "saved across calls",
                            26 | 27 => "reserved for the kernel",
                            28 => "global pointer",
                            29 => "stack pointer",
                            30 => "frame pointer",
                            31 => "return address, set by jal",
                            32 => "program counter: address of the next instruction",
                            33 => "high half of mult, remainder of div",
                            _ => "low half of mult, quotient of div",
                        });
                    });
                    row.col(|ui| {
                        paint(ui);
                        if k < 32 {
                            ui.label(RichText::new(k.to_string()).small().weak());
                        }
                    });
                    row.col(|ui| {
                        paint(ui);
                        match &mut self.reg_edit {
                            Some((ek, text)) if *ek == k => {
                                let r = ui.add(
                                    egui::TextEdit::singleline(text)
                                        .font(egui::TextStyle::Monospace)
                                        .desired_width(96.0)
                                        .return_key(None),
                                );
                                r.request_focus();
                                if enter(ui, &r) {
                                    commit = Some((k, text.clone()));
                                } else if ui.input(|i| i.key_pressed(Key::Escape)) || r.clicked_elsewhere() {
                                    commit = Some((usize::MAX, String::new()));
                                }
                            }
                            _ => {
                                let loc = reg_loc(k);
                                let mut tip = loc.map_or(String::new(), |l| origin_line(s, l));
                                if let Some(o) = old(k).filter(|_| changed) {
                                    tip = format!("Was {} before the last instruction\n{tip}", fmt_val(o, hex));
                                }
                                if editable && k != 0 {
                                    tip += "\nClick: where it comes from · double-click: edit";
                                }
                                let r = ui.add(egui::Label::new(RichText::new(fmt_val(v, hex)).monospace()).sense(egui::Sense::click()));
                                let r = r.on_hover_text(tip.trim());
                                if editable && k != 0 && r.double_clicked() {
                                    start_edit = Some((k, fmt_val(v, hex)));
                                } else if r.clicked() {
                                    open_origin = loc;
                                }
                            }
                        }
                    });
                    row.col(|ui| {
                        paint(ui);
                        ui.label(RichText::new((v as i32).to_string()).monospace().weak());
                    });
                });
            });
        if start_edit.is_some() {
            self.reg_edit = start_edit;
        }
        if open_origin.is_some() {
            self.origin = open_origin;
        }
        if let Some((k, text)) = commit {
            self.reg_edit = None;
            if k != usize::MAX {
                match parse_num(&text) {
                    Some(v) => {
                        set_reg(&mut s.cpu, k, v);
                        if let Some(l) = reg_loc(k) {
                            s.writer.insert(l, BY_HAND);
                        }
                    }
                    None => self.messages.push(Msg { text: format!("\"{text}\" is not a number"), line: None, error: true }),
                }
            }
        }
    }

    fn fpu(&mut self, ui: &mut Ui) {
        let Some(s) = &mut self.sim else {
            ui.label(RichText::new("Registers appear after assembling.").weak());
            return;
        };
        let hex = self.hex_val;
        let changed_bg = ACCENT.gamma_multiply(0.3);
        let editable = s.state != State::Running;
        ui.horizontal(|ui| {
            ui.label(RichText::new("Flags").small().strong())
                .on_hover_text("Condition flags 0-7: set by c.eq/c.lt/c.le, tested by bc1t/bc1f and movt/movf.");
            for cc in 0..8 {
                let mut on = s.cpu.fcc >> cc & 1 == 1;
                if ui.add_enabled(editable, egui::Checkbox::new(&mut on, cc.to_string())).changed() {
                    s.cpu.fcc ^= 1 << cc;
                    s.writer.insert(Loc::Fcc, BY_HAND);
                }
            }
        });
        ui.add_space(4.0);
        ui.style_mut().wrap_mode = Some(egui::TextWrapMode::Truncate);
        let cpu = &s.cpu;
        let changed = &s.changed;
        TableBuilder::new(ui)
            .id_salt("fpu")
            .striped(true)
            .auto_shrink(false)
            .column(Column::exact(48.0))
            .column(Column::exact(104.0))
            .column(Column::remainder())
            .header(22.0, |mut h| {
                for t in ["Name", "Float", "Double (pair)"] {
                    h.col(|ui| {
                        ui.label(RichText::new(t).small().strong());
                    });
                }
            })
            .body(|body| {
                body.rows(20.0, 32, |mut row| {
                    let n = row.index();
                    let v = cpu.f[n];
                    let hot = changed.contains(&(REG_ROWS + n));
                    let paint = |ui: &mut Ui| {
                        if hot {
                            ui.painter().rect_filled(ui.max_rect().expand(1.0), 0.0, changed_bg);
                        }
                    };
                    row.col(|ui| {
                        paint(ui);
                        ui.label(RichText::new(format!("$f{n}")).monospace().color(ACCENT));
                    });
                    row.col(|ui| {
                        paint(ui);
                        ui.monospace(if hex { format!("0x{v:08x}") } else { f32::from_bits(v).to_string() });
                    });
                    row.col(|ui| {
                        paint(ui);
                        if n % 2 == 0 {
                            let d = (cpu.f[n + 1] as u64) << 32 | v as u64;
                            ui.label(RichText::new(if hex { format!("0x{d:016x}") } else { f64::from_bits(d).to_string() }).monospace().weak());
                        }
                    });
                });
            });
    }

    // ---------------------------------------------------------- messages and run i/o

    fn io_panel(&mut self, ui: &mut Ui) {
        ui.horizontal(|ui| {
            tab(ui, &mut self.bottom, Bottom::Messages, &format!("{} Messages", icon::CHAT_TEXT));
            tab(ui, &mut self.bottom, Bottom::RunIo, &format!("{} Run I/O", icon::TERMINAL_WINDOW));
            tab(ui, &mut self.bottom, Bottom::Trace, &format!("{} Trace", icon::LIST_BULLETS))
                .on_hover_text("The last steps and what each changed. Click one to go back to it.");
            ui.with_layout(egui::Layout::right_to_left(Align::Center), |ui| {
                if ui.add(egui::Button::new(format!("{} Clear", icon::BROOM)).frame(false)).clicked() {
                    match self.bottom {
                        Bottom::Messages => self.messages.clear(),
                        Bottom::RunIo => self.run_io.clear(),
                        Bottom::Trace => {}
                    }
                }
            });
        });
        ui.add_space(6.0);
        let well = egui::Frame::new()
            .fill(ui.visuals().extreme_bg_color)
            .corner_radius(6)
            .inner_margin(egui::Margin::same(8));
        match self.bottom {
            Bottom::Messages => {
                let mut jump = None;
                well.show(ui, |ui| {
                    egui::ScrollArea::vertical().auto_shrink(false).stick_to_bottom(true).show(ui, |ui| {
                        for m in &self.messages {
                            let mut text = RichText::new(&m.text).monospace();
                            if m.error {
                                text = text.color(ui.visuals().error_fg_color);
                            }
                            if m.line.is_some() {
                                if ui.link(text).on_hover_text("Go to this line").clicked() {
                                    jump = m.line;
                                }
                            } else {
                                ui.label(text);
                            }
                        }
                    });
                });
                if let Some(l) = jump {
                    self.tab = Tab::Edit;
                    self.jump_line = Some(l);
                }
            }
            Bottom::Trace => {
                well.show(ui, |ui| self.trace(ui));
            }
            Bottom::RunIo => {
                let waiting = self.state() == Some(State::Input);
                let input_h = if self.sim.is_some() { 40.0 } else { 0.0 };
                well.show(ui, |ui| {
                    egui::ScrollArea::vertical()
                        .auto_shrink(false)
                        .stick_to_bottom(true)
                        .max_height(ui.available_height() - input_h)
                        .show(ui, |ui| {
                            ui.add(egui::Label::new(RichText::new(&self.run_io).monospace()).wrap());
                        });
                    if self.sim.is_some() {
                        ui.add_space(6.0);
                        ui.horizontal(|ui| {
                            let color = if waiting { Color32::from_rgb(230, 160, 50) } else { ui.visuals().weak_text_color() };
                            ui.label(RichText::new("›").monospace().strong().color(color));
                            let hint = if waiting {
                                "The program is waiting for input: type a line and press Enter"
                            } else {
                                "Input for the program (can be typed ahead)"
                            };
                            let send = ui
                                .with_layout(egui::Layout::right_to_left(Align::Center), |ui| {
                                    let send = ui.button("Send").clicked();
                                    let r = ui.add(
                                        egui::TextEdit::singleline(&mut self.input_line)
                                            .hint_text(hint)
                                            .desired_width(f32::INFINITY)
                                            .font(egui::TextStyle::Monospace)
                                            .return_key(None),
                                    );
                                    if waiting && !r.has_focus() && self.confirm.is_none() {
                                        r.request_focus();
                                    }
                                    send || enter(ui, &r)
                                })
                                .inner;
                            if send {
                                self.submit_input();
                            }
                        });
                    }
                });
            }
        }
    }

    // ---------------------------------------------------------- learning views

    fn datapath(&mut self, ui: &mut Ui) {
        let Some(s) = &self.sim else {
            ui.label("Assemble the program first (F3).");
            return;
        };
        let view = s.datapath_view();
        if self.anim.0 != s.steps {
            self.anim = (s.steps, Instant::now());
            self.stage_pick = None;
        }
        let fast = s.state == State::Running && self.speed > 4.0;
        let progress = match self.stage_pick {
            _ if fast => 5.0,
            Some(k) => k as f32 + 1.0,
            None => (self.anim.1.elapsed().as_secs_f32() / STAGE_SECS).min(5.0),
        };
        if progress < 5.0 && self.stage_pick.is_none() {
            ui.ctx().request_repaint();
        }
        // The stage being shown: the one picked, the one playing, or none once it has played.
        let current = self.stage_pick.or((progress < 5.0).then_some(progress.floor() as usize));
        let shown = current.unwrap_or(4);
        let mut pick = None;
        let mut replay = false;
        ui.horizontal(|ui| {
            match &view {
                Some(v) => {
                    ui.label(RichText::new(format!("step {}", s.steps)).small().weak());
                    ui.label(RichText::new(disasm(v.w, v.pc)).monospace().strong());
                    if let Some(&l) = s.prog.lines.get(&v.pc) {
                        let src = s.source.get(l - 1).map_or("", |t| t.split('#').next().unwrap_or("").trim());
                        ui.label(RichText::new(format!("line {l}: {src}")).weak());
                    }
                }
                None => {
                    ui.label(RichText::new("Step (F7) to watch an instruction travel through the CPU.").weak());
                }
            }
            ui.with_layout(egui::Layout::right_to_left(Align::Center), |ui| {
                ui.add_enabled_ui(view.is_some(), |ui| {
                    replay = ui
                        .button(format!("{} Replay", icon::ARROW_COUNTER_CLOCKWISE))
                        .on_hover_text("Play the last step again")
                        .clicked();
                    if ui.button(icon::CARET_RIGHT).on_hover_text("Next stage").clicked() {
                        pick = Some((shown + 1).min(4));
                    }
                    for (k, name) in datapath::STAGES.iter().enumerate().rev() {
                        let on = current == Some(k);
                        let text = RichText::new(name.split_whitespace().next().unwrap()).small().strong();
                        if ui
                            .add(egui::Button::new(if on { text.color(ACCENT) } else { text }).selected(on))
                            .on_hover_text(format!("Show the instruction up to {}", name.split_whitespace().nth(1).unwrap()))
                            .clicked()
                        {
                            pick = Some(k);
                        }
                    }
                    if ui.button(icon::CARET_LEFT).on_hover_text("Previous stage").clicked() {
                        pick = Some(shown.saturating_sub(1));
                    }
                });
            });
        });
        if replay {
            self.anim.1 = Instant::now();
            self.stage_pick = None;
        }
        if pick.is_some() {
            self.stage_pick = pick;
        }
        ui.add_space(4.0);
        datapath::draw(ui, view.as_ref(), progress, current);
    }

    fn pipeline(&mut self, ui: &mut Ui) {
        let Some(s) = &self.sim else {
            ui.label("Assemble the program first (F3).");
            return;
        };
        let code = s.pipeline_code();
        // ponytail: rescheduled every frame; cache by (steps, forwarding) if 5000 steps ever lag
        let t = pipeline::schedule(&code, self.forwarding);
        let first_step = s.steps + 1 - code.len() as u64;
        let mut forwarding = self.forwarding;
        let last = t.cycles.saturating_sub(1);
        let newest = t.at.last().map_or(0, |a| a[0]);
        let mut cycle = self.pipe_cycle.unwrap_or(newest).min(last);
        let mut follow = self.pipe_cycle.is_none();
        let weak = ui.visuals().weak_text_color();
        ui.horizontal(|ui| {
            ui.checkbox(&mut forwarding, "Forwarding")
                .on_hover_text("Pass results straight from the EX/MEM and MEM/WB registers to EX instead of waiting for write back");
            if code.is_empty() {
                return;
            }
            ui.add_space(6.0);
            let stalls: u64 = (0..code.len()).map(|i| t.stalls(i)).sum();
            let cpi = (t.cycles - 4) as f64 / code.len() as f64;
            chip(ui, &format!("{} instructions", code.len()), weak);
            chip(ui, &format!("{} cycles", t.cycles), weak);
            chip(ui, &format!("CPI {cpi:.2}"), if cpi > 1.0 { STALL } else { FORWARD })
                .on_hover_text("Cycles per instruction, not counting the 4 that fill the pipeline. 1.00 is ideal.");
            chip(ui, &format!("{stalls} stalls"), if stalls > 0 { STALL } else { weak })
                .on_hover_text("Cycles an instruction waited in IF or ID");
            chip(ui, &format!("{} flushed", t.flushes.len()), weak)
                .on_hover_text("Instructions fetched on the wrong path after a jump or a taken branch");
            ui.with_layout(egui::Layout::right_to_left(Align::Center), |ui| {
                if ui.selectable_label(follow, "Newest").on_hover_text("Follow the newest instruction").clicked() {
                    follow = true;
                }
                if ui.button(icon::CARET_RIGHT).on_hover_text("Next cycle (→)").clicked() {
                    (cycle, follow) = ((cycle + 1).min(last), false);
                }
                if ui.add(egui::Slider::new(&mut cycle, 0..=last).show_value(false)).changed() {
                    follow = false;
                }
                if ui.button(icon::CARET_LEFT).on_hover_text("Previous cycle (←)").clicked() {
                    (cycle, follow) = (cycle.saturating_sub(1), false);
                }
                ui.label(RichText::new(format!("cycle {cycle} / {last}")).monospace().strong());
            });
        });
        if code.is_empty() {
            ui.add_space(8.0);
            ui.label(RichText::new("Step (F7) or Run: the executed instructions appear here as they would flow through a 5-stage pipeline.").weak());
            self.forwarding = forwarding;
            return;
        }
        if ui.memory(|m| m.focused().is_none()) {
            ui.input(|i| {
                if i.key_pressed(Key::ArrowLeft) {
                    (cycle, follow) = (cycle.saturating_sub(1), false);
                }
                if i.key_pressed(Key::ArrowRight) {
                    (cycle, follow) = ((cycle + 1).min(last), false);
                }
            });
        }
        ui.add_space(6.0);
        // The chart starts with room for about eight rows; the rest goes to the drawing.
        let chart_h = (ui.available_height() * 0.45).min(24.0 * 9.0 + 4.0);
        let mut picked = None;
        egui::Panel::top("pipeline_chart").frame(egui::Frame::NONE).resizable(true).default_size(chart_h).show(ui, |ui| {
            picked = pipeline_chart(ui, s, &code, &t, first_step, cycle);
        });
        egui::CentralPanel::default().frame(egui::Frame::NONE).show(ui, |ui| {
            ui.add_space(6.0);
            let views: Vec<Option<(usize, bool, datapath::View)>> = (0..5)
                .map(|st| t.in_stage(st, cycle).and_then(|(i, stalled)| Some((i, stalled, s.view_at(i)?))))
                .collect();
            let slots: [datapath::Slot; 5] = std::array::from_fn(|st| match &views[st] {
                Some((i, stalled, v)) => datapath::Slot::Busy(v, pipe_color(first_step + *i as u64), disasm(v.w, v.pc), *stalled),
                None => t
                    .flushes
                    .iter()
                    .find(|f| st == 0 && f.fetched <= cycle && cycle < f.id.unwrap_or(f.gone) || st == 1 && f.id == Some(cycle))
                    .map_or(datapath::Slot::Bubble, |f| datapath::Slot::Flushed(format!("0x{:08x}", f.pc))),
            });
            // The drawing is limited by height, so the stage cards go in a column beside it.
            egui::Panel::left("stage_cards").frame(egui::Frame::NONE).resizable(false).exact_size(250.0).show(ui, |ui| {
                stage_cards(ui, &slots);
            });
            egui::CentralPanel::default().frame(egui::Frame::NONE).show(ui, |ui| datapath::draw_pipeline(ui, &slots));
        });
        self.forwarding = forwarding;
        if let Some(c) = picked {
            (cycle, follow) = (c, false);
        }
        self.pipe_cycle = (!follow).then_some(cycle);
    }

    fn trace(&mut self, ui: &mut Ui) {
        let Some(s) = &self.sim else {
            ui.label(RichText::new("Assemble and step through a program to see its history here.").weak());
            return;
        };
        if s.history.is_empty() {
            ui.label(RichText::new("Each executed instruction appears here with what it changed.").weak());
            return;
        }
        let first = s.steps + 1 - s.history.len() as u64;
        let mut back_to = None;
        let height = ui.available_height() - 24.0;
        ui.style_mut().wrap_mode = Some(egui::TextWrapMode::Truncate);
        TableBuilder::new(ui)
            .id_salt("trace")
            .striped(true)
            .auto_shrink(false)
            .stick_to_bottom(true)
            .min_scrolled_height(0.0)
            .max_scroll_height(height)
            .sense(egui::Sense::click())
            .column(Column::exact(60.0))
            .column(Column::exact(92.0))
            .column(Column::exact(210.0))
            .column(Column::remainder().clip(true))
            .header(20.0, |mut h| {
                for t in ["Step", "Address", "Instruction", "Changed"] {
                    h.col(|ui| {
                        ui.label(RichText::new(t).small().strong());
                    });
                }
            })
            .body(|body| {
                body.rows(20.0, s.history.len(), |mut row| {
                    let k = row.index();
                    let snap = &s.history[k];
                    let n = first + k as u64;
                    row.set_selected(n == s.steps);
                    row.col(|ui| {
                        ui.label(RichText::new(n.to_string()).monospace().weak());
                    });
                    row.col(|ui| {
                        ui.monospace(format!("0x{:08x}", snap.pc));
                    });
                    row.col(|ui| {
                        ui.monospace(disasm(s.cpu.mem.word(snap.pc), snap.pc));
                    });
                    row.col(|ui| {
                        let text = snap.effects.iter().map(|&(l, a, b)| format!("{l}: {} → {}", readable(a), readable(b))).collect::<Vec<_>>().join("   ");
                        ui.label(RichText::new(text).monospace().color(ACCENT));
                    });
                    if row.response().on_hover_text("Click to go back to right after this step").clicked() {
                        back_to = Some(n);
                    }
                });
            });
        if let Some(n) = back_to
            && let Some(s) = &mut self.sim
            && s.state != State::Running
        {
            while s.steps > n && !s.history.is_empty() {
                s.backstep();
            }
        }
    }

    /// "Where does this value come from": the chain of steps that produced it.
    fn origin_window(&mut self, ctx: &egui::Context) {
        let (Some(loc), Some(s)) = (self.origin, &self.sim) else { return };
        let mut open = true;
        let mut goto = None;
        egui::Window::new(format!("Where {loc} comes from"))
            .open(&mut open)
            .default_width(520.0)
            .default_height(320.0)
            .show(ctx, |ui| {
                ui.label(RichText::new(format!("{loc} = {}", readable(loc_value(&s.cpu, loc)))).monospace().strong());
                ui.add_space(4.0);
                egui::ScrollArea::vertical().auto_shrink(false).show(ui, |ui| {
                    origin_tree(ui, s, loc, s.writer.get(&loc).copied(), 0, &mut goto);
                });
            });
        if !open {
            self.origin = None;
        }
        if let Some(pc) = goto {
            self.tab = Tab::Execute;
            self.scroll_text_to = Some(pc);
        }
    }

    // ---------------------------------------------------------- tools

    fn bitmap_window(&mut self, ctx: &egui::Context) {
        let mut open = self.bitmap.open;
        egui::Window::new(format!("{} Bitmap Display", icon::MONITOR)).open(&mut open).resizable(false).show(ctx, |ui| {
            let b = &mut self.bitmap;
            ui.label("Each unit is one word of memory: 0x00RRGGBB, row by row from the base address.");
            egui::Grid::new("bitmap_cfg").num_columns(2).show(ui, |ui| {
                let pick = |ui: &mut Ui, id: &str, v: &mut u32, opts: &[u32]| {
                    egui::ComboBox::from_id_salt(id).selected_text(v.to_string()).show_ui(ui, |ui| {
                        for &o in opts {
                            ui.selectable_value(v, o, o.to_string());
                        }
                    });
                };
                ui.label("Unit size (pixels)");
                pick(ui, "unit", &mut b.unit, &[1, 2, 4, 8, 16, 32]);
                ui.end_row();
                ui.label("Display width");
                pick(ui, "width", &mut b.width, &[64, 128, 256, 512, 1024]);
                ui.end_row();
                ui.label("Display height");
                pick(ui, "height", &mut b.height, &[64, 128, 256, 512, 1024]);
                ui.end_row();
                ui.label("Base address");
                egui::ComboBox::from_id_salt("bbase").selected_text(format!("0x{:08x}", b.base)).show_ui(ui, |ui| {
                    for (n, a) in [("global data", 0x1000_0000), ("$gp", 0x1000_8000), ("static data", DATA_BASE), ("heap", 0x1004_0000), ("MMIO", 0xffff_0000)] {
                        ui.selectable_value(&mut b.base, a, format!("0x{a:08x} ({n})"));
                    }
                });
                ui.end_row();
            });
            let (cols, rows) = ((b.width / b.unit).max(1) as usize, (b.height / b.unit).max(1) as usize);
            let mut img = egui::ColorImage::filled([cols, rows], Color32::BLACK);
            if let Some(s) = &self.sim {
                for (k, px) in img.pixels_mut().iter_mut().enumerate() {
                    let w = s.cpu.mem.word(b.base.wrapping_add(4 * k as u32));
                    *px = Color32::from_rgb((w >> 16) as u8, (w >> 8) as u8, w as u8);
                }
            }
            let tex = b.texture.get_or_insert_with(|| ctx.load_texture("bitmap", img.clone(), egui::TextureOptions::NEAREST));
            tex.set(img, egui::TextureOptions::NEAREST);
            ui.image((tex.id(), vec2(b.width as f32, b.height as f32)));
        });
        self.bitmap.open = open;
        if open && self.state() == Some(State::Running) {
            ctx.request_repaint();
        }
    }

    fn about_window(&mut self, ctx: &egui::Context) {
        egui::Window::new("About rmars").open(&mut self.about).collapsible(false).resizable(false).show(ctx, |ui| {
            ui.heading(format!("rmars {}", env!("CARGO_PKG_VERSION")));
            ui.label("A MIPS32 assembler and simulator written in Rust.");
            ui.label("Compatible with MARS, the MIPS Assembler and Runtime Simulator by Pete Sanderson and Kenneth Vollmar (Missouri State University). rmars is an independent project.");
            ui.hyperlink("https://github.com/eduardperreca/rmars");
            ui.label("MIT License");
        });
    }

    fn help_window(&mut self, ctx: &egui::Context) {
        let mut open = self.help;
        egui::Window::new(format!("{} Help", icon::QUESTION)).open(&mut open).default_size([720.0, 520.0]).show(ctx, |ui| {
            ui.horizontal(|ui| {
                for (k, t) in ["Overview", "Instructions", "Pseudo-instructions", "Directives", "Syscalls", "Shortcuts"].iter().enumerate() {
                    ui.selectable_value(&mut self.help_tab, k, *t);
                }
            });
            if (1..=4).contains(&self.help_tab) {
                ui.add(egui::TextEdit::singleline(&mut self.help_filter).hint_text(format!("{} search", icon::MAGNIFYING_GLASS)));
            }
            ui.separator();
            let f = self.help_filter.to_lowercase();
            egui::ScrollArea::vertical().auto_shrink(false).show(ui, |ui| {
                let table = |ui: &mut Ui, id: &str, rows: &[(&str, &str)]| {
                    egui::Grid::new(id).striped(true).num_columns(2).show(ui, |ui| {
                        for (a, b) in rows.iter().filter(|(a, b)| a.to_lowercase().contains(&f) || b.to_lowercase().contains(&f)) {
                            ui.monospace(*a);
                            ui.label(*b);
                            ui.end_row();
                        }
                    });
                };
                match self.help_tab {
                    0 => {
                        for (title, body) in OVERVIEW {
                            ui.label(RichText::new(*title).strong().size(15.0));
                            ui.label(*body);
                            ui.add_space(8.0);
                        }
                    }
                    1 => table(ui, "ins", INSTRUCTIONS),
                    2 => table(ui, "pseudo", PSEUDO),
                    3 => table(ui, "dir", DIRECTIVES),
                    4 => table(ui, "sys", SYSCALLS),
                    _ => table(ui, "keys", SHORTCUTS),
                }
            });
        });
        self.help = open;
    }
}

// ---------------------------------------------------------------- helpers

const ACCENT: Color32 = Color32::from_rgb(222, 96, 58); // Mars rust

fn style(ctx: &egui::Context) {
    use egui::{FontFamily as F, TextStyle::*};
    ctx.all_styles_mut(|s| {
        s.text_styles = [
            (Heading, FontId::new(18.0, F::Proportional)),
            (Body, FontId::new(14.0, F::Proportional)),
            (Button, FontId::new(14.0, F::Proportional)),
            (Small, FontId::new(11.5, F::Proportional)),
            (Monospace, FontId::new(13.0, F::Monospace)),
        ]
        .into();
        s.spacing.item_spacing = vec2(8.0, 6.0);
        s.spacing.button_padding = vec2(10.0, 5.0);
        s.spacing.interact_size.y = 26.0;
        let v = &mut s.visuals;
        v.selection.bg_fill = ACCENT.gamma_multiply(0.55);
        v.selection.stroke.color = if v.dark_mode { Color32::WHITE } else { Color32::from_rgb(60, 20, 10) };
        v.hyperlink_color = ACCENT;
        v.window_corner_radius = 10.into();
        v.menu_corner_radius = 8.into();
        for w in [&mut v.widgets.inactive, &mut v.widgets.hovered, &mut v.widgets.active, &mut v.widgets.open] {
            w.corner_radius = 6.into();
        }
        if v.dark_mode {
            v.panel_fill = Color32::from_rgb(24, 25, 28);
            v.window_fill = Color32::from_rgb(32, 34, 38);
            v.extreme_bg_color = Color32::from_rgb(17, 18, 20);
            v.faint_bg_color = Color32::from_rgb(29, 31, 35);
        }
    });
}

/// A flat tab button: accent underline when selected.
fn tab<T: PartialEq + Copy>(ui: &mut Ui, current: &mut T, value: T, label: &str) -> egui::Response {
    let on = *current == value;
    let text = if on { RichText::new(label).strong() } else { RichText::new(label).color(ui.visuals().weak_text_color()) };
    let r = ui.add(egui::Button::new(text).frame(false));
    if on {
        let rect = r.rect;
        ui.painter().hline(rect.x_range().shrink(4.0), rect.bottom() + 1.0, egui::Stroke::new(2.0, ACCENT));
    }
    if r.clicked() {
        *current = value;
    }
    r
}

const STAGE_SECS: f32 = 0.22; // datapath animation: time per stage

/// The colour of an instruction in the pipeline views, by its step number.
fn pipe_color(step: u64) -> Color32 {
    const PALETTE: [Color32; 5] = [
        Color32::from_rgb(222, 96, 58),
        Color32::from_rgb(80, 155, 230),
        Color32::from_rgb(100, 185, 110),
        Color32::from_rgb(190, 130, 225),
        Color32::from_rgb(225, 175, 60),
    ];
    PALETTE[(step % 5) as usize]
}

/// An instruction shortened to fit a pipeline stage label.
fn short(text: &str) -> String {
    let t: String = text.chars().take(22).collect();
    if t.len() < text.len() { format!("{t}…") } else { t }
}

/// Why instruction `i` waits: the register it needs and the instruction producing it.
fn stall_reason(s: &Sim, code: &[pipeline::Instr], t: &pipeline::Timing, i: usize, first_step: u64) -> String {
    let producer = code[i].reads.iter().filter(|l| !matches!(l, Loc::Mem(_))).filter_map(|&l| {
        let p = (0..i).rev().find(|&p| code[p].writes.contains(&l))?;
        Some((t.at[p][4], l, p))
    });
    match producer.max_by_key(|x| x.0) {
        Some((_, l, p)) if t.at[p][4] >= t.at[i][1] => {
            let what = disasm(s.cpu.mem.word(code[p].pc), code[p].pc);
            format!("Waits for {l} from step {}: {what}", first_step + p as u64)
        }
        _ => "Waits because the instruction ahead is stalled".into(),
    }
}

const STALL: Color32 = Color32::from_rgb(230, 160, 50);
const FORWARD: Color32 = Color32::from_rgb(90, 200, 140);

/// A small rounded tag.
fn chip(ui: &mut Ui, text: &str, color: Color32) -> egui::Response {
    egui::Frame::new()
        .stroke(egui::Stroke::new(1.0, color.gamma_multiply(0.5)))
        .corner_radius(10)
        .inner_margin(egui::Margin::symmetric(8, 1))
        .show(ui, |ui| ui.label(RichText::new(text).small().color(color)))
        .inner
}

/// Five cards, one per stage, saying what each holds in the selected cycle.
fn stage_cards(ui: &mut Ui, slots: &[datapath::Slot; 5]) {
    const NAMES: [&str; 5] = ["Fetch", "Decode", "Execute", "Memory", "Write back"];
    let weak = ui.visuals().weak_text_color();
    let text = ui.visuals().text_color();
    ui.spacing_mut().item_spacing.y = 5.0;
    {
        for k in 0..5 {
            let ui = &mut *ui;
            let (color, what, tag) = match &slots[k] {
                datapath::Slot::Busy(_, c, l, stalled) => (*c, l.as_str(), stalled.then_some(("stalled", STALL))),
                datapath::Slot::Bubble => (weak, "bubble", None),
                datapath::Slot::Flushed(pc) => (weak, pc.as_str(), Some(("flushed", weak))),
            };
            let busy = matches!(slots[k], datapath::Slot::Busy(..));
            egui::Frame::new()
                .fill(if busy { color.gamma_multiply(0.12) } else { Color32::TRANSPARENT })
                .stroke(egui::Stroke::new(1.0, color.gamma_multiply(if busy { 0.8 } else { 0.35 })))
                .corner_radius(8)
                .inner_margin(egui::Margin::symmetric(8, 4))
                .show(ui, |ui| {
                    ui.set_width(ui.available_width());
                    ui.horizontal(|ui| {
                        ui.label(RichText::new(pipeline::STAGES[k]).strong().color(if busy { color } else { weak })).on_hover_text(NAMES[k]);
                        if let Some((tag, c)) = tag {
                            ui.label(RichText::new(tag).small().color(c));
                        }
                        let what = RichText::new(what).monospace().color(if busy { text } else { weak });
                        ui.add(egui::Label::new(what).truncate());
                    });
                });
        }
    }
}

/// The pipeline diagram: one row per instruction, one column per cycle. Returns a clicked cycle.
fn pipeline_chart(ui: &mut Ui, s: &Sim, code: &[pipeline::Instr], t: &pipeline::Timing, first_step: u64, cycle: u64) -> Option<u64> {
    use egui::{Align2, Rect, Sense, Stroke, StrokeKind, pos2};
    let (label_w, row_h) = (230.0, 24.0);
    let width = ui.available_width();
    let ncols = (((width - label_w) / 44.0) as u64).clamp(6, 60);
    let cell_w = (width - label_w) / ncols as f32;
    // The selected cycle sits about two thirds across, as far as the run allows.
    let c0 = cycle.saturating_sub(ncols * 2 / 3).min(t.cycles.saturating_sub(ncols));
    let c1 = c0 + ncols - 1;
    // Rows: real instructions and wrong-path fetches, in fetch order.
    let mut rows: Vec<(u64, Option<usize>, Option<usize>)> = Vec::new();
    for (i, a) in t.at.iter().enumerate() {
        if a[0] <= c1 && a[4] >= c0 {
            rows.push((a[0], Some(i), None));
        }
    }
    for (k, f) in t.flushes.iter().enumerate() {
        if f.fetched <= c1 && f.gone >= c0 {
            rows.push((f.fetched, None, Some(k)));
        }
    }
    rows.sort_by_key(|r| r.0);
    let text = ui.visuals().text_color();
    let weak = ui.visuals().weak_text_color();
    let font = FontId::monospace(12.0);
    let small = FontId::proportional(11.0);
    let x_at = |left: f32, c: u64| left + label_w + (c as f32 - c0 as f32) * cell_w; // signed: cells may start left of c0
    let col_of = |left: f32, x: f32| (x > left + label_w).then(|| c0 + ((x - left - label_w) / cell_w) as u64);
    let mut picked = None;

    // Header with the cycle numbers, outside the scroll area so it stays in place.
    let (head, head_resp) = ui.allocate_exact_size(vec2(width, row_h), Sense::click());
    let p = ui.painter_at(head);
    p.text(pos2(head.left() + 8.0, head.center().y), Align2::LEFT_CENTER, "step   instruction", small.clone(), weak);
    for c in (c0..=c1).filter(|&c| c < t.cycles) {
        let r = Rect::from_min_size(pos2(x_at(head.left(), c) + 4.0, head.top() + 3.0), vec2(cell_w - 8.0, row_h - 6.0));
        if c == cycle {
            p.rect_filled(r, 9.0, ACCENT);
        }
        p.text(r.center(), Align2::CENTER_CENTER, c.to_string(), small.clone(), if c == cycle { Color32::WHITE } else { weak });
    }
    if head_resp.clicked() {
        picked = head_resp.interact_pointer_pos().and_then(|at| col_of(head.left(), at.x));
    }
    head_resp.on_hover_text("Click a cycle to see what each stage holds");

    // Scroll the instructions of a newly selected cycle into view.
    let seen = ui.scope_id().with("pipeline_chart_cycle");
    let jump = ui.data(|d| d.get_temp::<u64>(seen)) != Some(cycle);
    ui.data_mut(|d| d.insert_temp(seen, cycle));

    egui::ScrollArea::vertical().auto_shrink(false).show(ui, |ui| {
        let size = vec2(width, row_h * rows.len() as f32);
        let (rect, resp) = ui.allocate_exact_size(size, Sense::click());
        let painter = ui.painter_at(rect);
        let x_of = |c: u64| x_at(rect.left(), c);
        let pointer = resp.hover_pos();
        let mut tip = None;
        let mut live_rows: Option<Rect> = None;
        let mut cell_rects = HashMap::new();
        painter.rect_filled(Rect::from_min_size(pos2(x_of(cycle), rect.top()), vec2(cell_w, size.y)), 0.0, ACCENT.gamma_multiply(0.07));
        for (row, &(_, ins, flush)) in rows.iter().enumerate() {
            let y = rect.top() + row_h * row as f32;
            let row_rect = Rect::from_min_size(pos2(rect.left(), y), vec2(width, row_h));
            if pointer.is_some_and(|p| row_rect.contains(p)) {
                painter.rect_filled(row_rect, 4.0, text.gamma_multiply(0.04));
            }
            let mid = y + row_h / 2.0;
            let cell = |c: u64| Rect::from_min_size(pos2(x_of(c) + 2.0, y + 2.0), vec2(cell_w - 4.0, row_h - 4.0));
            let draw_cell = |c: u64, name: &str, fill: Color32, stroke: Stroke, ink: Color32| {
                let r = cell(c);
                painter.rect(r, 5.0, fill, stroke, StrokeKind::Inside);
                painter.text(r.center(), Align2::CENTER_CENTER, name, small.clone(), ink);
                pointer.is_some_and(|p| r.contains(p))
            };
            if let Some(i) = ins {
                let step = first_step + i as u64;
                let color = pipe_color(step);
                let a = t.at[i];
                let live = a[0] <= cycle && cycle <= a[4];
                if live {
                    live_rows = Some(live_rows.map_or(row_rect, |r| r.union(row_rect)));
                }
                let label = disasm(s.cpu.mem.word(code[i].pc), code[i].pc);
                painter.circle_filled(pos2(rect.left() + 10.0, mid), 4.0, color);
                painter.text(pos2(rect.left() + 48.0, mid), Align2::RIGHT_CENTER, step.to_string(), font.clone(), weak);
                painter.text(pos2(rect.left() + 58.0, mid), Align2::LEFT_CENTER, short(&label), font.clone(), if live { text } else { weak });
                for (st, name) in pipeline::STAGES.iter().enumerate() {
                    cell_rects.insert((i, st), cell(a[st]));
                    if a[st] < c0 || a[st] > c1 {
                        continue;
                    }
                    let now = a[st] == cycle;
                    let stroke = Stroke::new(if now { 1.8 } else { 1.0 }, color);
                    if draw_cell(a[st], name, color.gamma_multiply(if now { 0.6 } else { 0.25 }), stroke, text) {
                        tip = Some(format!("Step {step}: {label}\n{name} in cycle {}", a[st]));
                    }
                }
                // Stalls: waiting in IF or ID.
                for st in 0..2 {
                    for c in (a[st] + 1..a[st + 1]).filter(|c| (c0..=c1).contains(c)) {
                        if draw_cell(c, "stall", STALL.gamma_multiply(0.15), Stroke::new(1.0, STALL.gamma_multiply(0.7)), STALL) {
                            tip = Some(format!("Stalled in {}\n{}", pipeline::STAGES[st], stall_reason(s, code, t, i, first_step)));
                        }
                    }
                }
            }
            if let Some(k) = flush {
                let f = &t.flushes[k];
                painter.text(pos2(rect.left() + 58.0, mid), Align2::LEFT_CENTER, format!("0x{:08x}  flushed", f.pc), font.clone(), weak);
                let by = disasm(s.cpu.mem.word(code[f.after].pc), code[f.after].pc);
                let mut cells: Vec<(u64, &str)> = (f.fetched..f.id.unwrap_or(f.gone)).map(|c| (c, if c == f.fetched { "IF" } else { "stall" })).collect();
                cells.extend(f.id.map(|c| (c, "ID")));
                for (c, name) in cells.into_iter().filter(|(c, _)| (c0..=c1).contains(c)) {
                    if draw_cell(c, name, Color32::TRANSPARENT, Stroke::new(1.0, weak.gamma_multiply(0.6)), weak) {
                        tip = Some(format!("Fetched on the wrong path and thrown away:\n{by} changed the next PC"));
                    }
                }
                if (c0..=c1).contains(&f.gone) {
                    painter.text(cell(f.gone).center(), Align2::CENTER_CENTER, icon::X, small.clone(), weak);
                }
            }
        }
        // Forwarding: from the stage that has the value to the EX that uses it.
        for f in &t.forwards {
            let (Some(from), Some(to)) = (cell_rects.get(&(f.from, f.stage - 1)), cell_rects.get(&(f.to, 2))) else { continue };
            if t.at[f.from][f.stage - 1] < c0 || t.at[f.to][2] > c1 {
                continue;
            }
            // The value leaves at the end of one cycle and enters EX at the start of the next:
            // a vertical arrow in the gap between the two cells.
            let x = (from.right() + to.left()) / 2.0;
            let (a, b) = (pos2(x, from.center().y), pos2(x, to.center().y));
            painter.line_segment([a, b - vec2(0.0, 5.0)], Stroke::new(2.0, FORWARD));
            painter.circle_filled(a, 3.0, FORWARD);
            painter.add(egui::Shape::convex_polygon(vec![b, b - vec2(4.0, 6.0), b - vec2(-4.0, 6.0)], FORWARD, Stroke::NONE));
            if pointer.is_some_and(|p| Rect::from_two_pos(a, b).expand2(vec2(5.0, 0.0)).contains(p)) {
                let src = if f.stage == 3 { "EX/MEM" } else { "MEM/WB" };
                tip = Some(format!("Forwarding: {} goes from the {src} register straight into EX", f.loc));
            }
        }
        if jump && let Some(r) = live_rows {
            ui.scroll_to_rect(r, Some(Align::Center));
        }
        if resp.clicked() {
            picked = resp.interact_pointer_pos().and_then(|at| col_of(rect.left(), at.x));
        }
        if let Some(text) = tip {
            resp.on_hover_text_at_pointer(text);
        }
    });
    picked.filter(|&c| c < t.cycles)
}

fn reg_loc(k: usize) -> Option<Loc> {
    match k {
        0..32 => Some(Loc::Reg(k as u8)),
        33 => Some(Loc::Hi),
        34 => Some(Loc::Lo),
        32 => None,
        _ => Some(Loc::F((k - REG_ROWS) as u8)),
    }
}

/// One line saying which step last wrote `l`.
/// In `Sim::writer`: the value was edited by hand rather than written by a step.
const BY_HAND: u64 = u64::MAX;

fn origin_line(s: &Sim, l: Loc) -> String {
    match s.writer.get(&l) {
        None => "Not written yet: initial value".into(),
        Some(&BY_HAND) => "Edited by hand".into(),
        Some(&n) => match s.snap(n) {
            Some(snap) => {
                let line = s.prog.lines.get(&snap.pc).map_or(String::new(), |l| format!("line {l}, "));
                format!("Set by {line}step {n}: {}", disasm(s.cpu.mem.word(snap.pc), snap.pc))
            }
            None => format!("Set by step {n} (older than the kept history)"),
        },
    }
}

/// A node of the provenance tree: `l` as written by step `by`, then what that step read.
fn origin_tree(ui: &mut Ui, s: &Sim, l: Loc, by: Option<u64>, depth: usize, goto: &mut Option<u32>) {
    let Some(n) = by else {
        ui.label(RichText::new(format!("{l}: initial value")).monospace().weak());
        return;
    };
    if n == BY_HAND {
        ui.label(RichText::new(format!("{l}: edited by hand")).monospace().weak());
        return;
    }
    let Some(snap) = s.snap(n) else {
        ui.label(RichText::new(format!("{l} ← step {n} (older than the kept history)")).monospace().weak());
        return;
    };
    let value = snap.effects.iter().find(|e| e.0 == l).map_or(String::new(), |e| format!(" = {}", readable(e.2)));
    let line = s.prog.lines.get(&snap.pc).map_or(String::new(), |l| format!("  · line {l}"));
    let head = format!("{l}{value}  ←  {}{line}  · step {n}", disasm(s.cpu.mem.word(snap.pc), snap.pc));
    let id = ui.scope_id().with(("origin", n, format!("{l}")));
    let reads: Vec<_> = snap.reads.clone();
    if reads.is_empty() || depth >= 12 {
        if ui.link(RichText::new(head).monospace()).on_hover_text("Show this instruction").clicked() {
            *goto = Some(snap.pc);
        }
        return;
    }
    egui::collapsing_header::CollapsingState::load_with_default_open(ui.ctx(), id, depth < 3)
        .show_header(ui, |ui| {
            if ui.link(RichText::new(head).monospace()).on_hover_text("Show this instruction").clicked() {
                *goto = Some(snap.pc);
            }
        })
        .body(|ui| {
            for (rl, rby) in reads {
                origin_tree(ui, s, rl, rby, depth + 1, goto);
            }
        });
}

fn section(ui: &mut Ui, title: &str, hint: &str) {
    ui.label(RichText::new(title.to_uppercase()).small().strong().color(ui.visuals().weak_text_color()))
        .on_hover_text(hint);
}

/// Enter in a single-line field (built with `.return_key(None)` so it keeps focus).
fn enter(ui: &Ui, r: &egui::Response) -> bool {
    r.has_focus() && ui.input(|i| i.key_pressed(Key::Enter))
}

fn fmt_addr(a: u32, hex: bool) -> String {
    if hex { format!("0x{a:08x}") } else { a.to_string() }
}

fn fmt_val(v: u32, hex: bool) -> String {
    if hex { format!("0x{v:08x}") } else { (v as i32).to_string() }
}

fn printable(b: u8) -> char {
    match b {
        0 => '·',
        b'\n' => '⏎',
        0x20..=0x7e => b as char,
        _ => '.',
    }
}

fn parse_num(s: &str) -> Option<u32> {
    let s = s.trim();
    let (neg, s) = s.strip_prefix('-').map_or((false, s), |r| (true, r));
    let v = match s.strip_prefix("0x").or(s.strip_prefix("0X")) {
        Some(h) => u32::from_str_radix(h, 16).ok()?,
        None => s.parse::<u32>().ok()?,
    };
    Some(if neg { v.wrapping_neg() } else { v })
}

/// Syntax colouring for the editor, one line at a time.
fn highlight(src: &str, font: &FontId, dark: bool) -> LayoutJob {
    let pal = |r, g, b, lr, lg, lb| if dark { Color32::from_rgb(r, g, b) } else { Color32::from_rgb(lr, lg, lb) };
    let plain = pal(220, 220, 220, 30, 30, 30);
    let comment = pal(110, 140, 110, 90, 130, 90);
    let directive = pal(200, 140, 230, 140, 60, 170);
    let register = pal(240, 170, 90, 180, 90, 0);
    let number = pal(120, 190, 240, 20, 100, 180);
    let string = pal(150, 210, 120, 40, 130, 40);
    let mnemonic = pal(110, 170, 255, 0, 70, 190);
    let label = pal(255, 220, 120, 150, 100, 0);
    let mut job = LayoutJob::default();
    let mut put = |s: &str, c: Color32| job.append(s, 0.0, TextFormat::simple(font.clone(), c));
    for line in src.split_inclusive('\n') {
        let b = line.as_bytes();
        let mut i = 0;
        let mut seen_word = false;
        while i < b.len() {
            let c = b[i];
            let start = i;
            let color = match c {
                b'#' => {
                    i = b.len();
                    comment
                }
                b'"' | b'\'' => {
                    i += 1;
                    while i < b.len() && b[i] != c && b[i] != b'\n' {
                        i += if b[i] == b'\\' { 2 } else { 1 };
                    }
                    i = (i + 1).min(b.len());
                    string
                }
                b'$' => {
                    i += 1;
                    while i < b.len() && b[i].is_ascii_alphanumeric() {
                        i += 1;
                    }
                    register
                }
                b'0'..=b'9' => {
                    while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'.') {
                        i += 1;
                    }
                    number
                }
                _ if c.is_ascii_alphabetic() || c == b'_' || c == b'.' => {
                    while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'.') {
                        i += 1;
                    }
                    if c == b'.' {
                        directive
                    } else if b.get(i) == Some(&b':') {
                        label
                    } else if !seen_word {
                        seen_word = true;
                        mnemonic
                    } else {
                        plain
                    }
                }
                _ => {
                    i += 1;
                    while i < b.len() && !b"#\"'$_.".contains(&b[i]) && !b[i].is_ascii_alphanumeric() {
                        i += 1;
                    }
                    plain
                }
            };
            // Keep multi-byte UTF-8 intact: extend to a char boundary.
            while i < line.len() && !line.is_char_boundary(i) {
                i += 1;
            }
            let i2 = i.min(line.len());
            put(&line[start..i2], color);
            i = i2;
        }
    }
    job
}

// ---------------------------------------------------------------- help content

const OVERVIEW: &[(&str, &str)] = &[
    (
        "Workflow",
        "1. Write or open a program in the Edit tab.\n2. Assemble it (F3). Errors are listed under Messages: click one to jump to its line.\n3. The Execute tab opens. Run it with Go (F5), or one instruction at a time with Step (F7). Backstep (F8) undoes instructions, memory included.\n4. Program output and keyboard input are in Run I/O at the bottom.",
    ),
    (
        "Edit tab",
        "A code editor with line numbers and syntax colours. Lines with assembly errors have red line numbers. Files can also be opened by dropping them on the window.",
    ),
    (
        "Datapath tab",
        "The single-cycle CPU, with the path of the last executed instruction lit up stage by stage (IF fetch, ID decode, EX execute, MEM memory, WB write back) and the values on the wires. The control signals are drawn on the units they drive. Hover a wire or a unit for what it is; click a stage (or use the arrows) to stop there; Replay plays the step again. In the Registers panel, the registers the instruction read are outlined and the one it wrote is filled.",
    ),
    (
        "Pipeline tab",
        "The executed instructions replayed on a classic 5-stage pipeline (no delay slot, branches predicted not taken). The chart has one row per instruction and one column per cycle: stall cells show an instruction waiting for a value, green arrows show forwarding, and grey rows are wrong-path fetches thrown away after a jump (resolved in ID) or a taken branch (resolved in EX). Click a cycle, drag the slider or use the arrow keys: the cards and the drawing show what each stage holds in that cycle. Turn Forwarding off to see how many more stalls the program needs.",
    ),
    (
        "Trace and where a value comes from",
        "The Trace tab lists the last steps and what each changed; click a row to go back to it. Click a register value (or a memory word that was written) to see the chain of instructions that produced it. Hover the highlighted instruction in the Text Segment for its effect with the current values.",
    ),
    (
        "Execute tab: Text Segment",
        "One row per machine instruction. Address is where it lives in memory, Code is the 32-bit word, Basic is the real instruction (pseudo-instructions such as li or la become one or more of these), and Source is the line you wrote. The highlighted row is the next instruction to run. Tick Bkpt to set a breakpoint: Go stops before running that instruction.",
    ),
    (
        "Execute tab: Data Segment",
        "Memory as 32-bit words, eight per row. Pick a region from the menu (.data, heap, $gp, $sp, …) or type an address. Words written by the last instruction are highlighted. The ASCII box shows the bytes as characters instead, in memory order.",
    ),
    (
        "Labels",
        "Every label in the program with its address. Click a data label to show it in the Data Segment.",
    ),
    (
        "Registers",
        "The 32 general registers plus pc, hi and lo. Registers changed by the last instruction are highlighted. Double-click a value to edit it while the program is not running (decimal or 0x hex). Coproc 1 shows the floating-point registers: each even/odd pair also forms a double, and the eight condition flags are below.",
    ),
    (
        "Run speed",
        "How many instructions per second Go executes. At \"max\" it runs as fast as possible; low speeds let you watch the highlight move through the code.",
    ),
    (
        "Bitmap Display (Tools)",
        "Draws a region of memory as pixels, one word per unit, in 0x00RRGGBB format. With the default 8×8 units on 512×256 it shows 64×32 words starting at the base address.",
    ),
    (
        "Differences from MARS",
        "Not yet supported: exception handlers (.ktext, coprocessor 0), .macro, .include, the keyboard and display MMIO tool, and editing memory cells. Branch delay slots are off, as in the MARS default.",
    ),
];

const INSTRUCTIONS: &[(&str, &str)] = &[
    ("add $t1, $t2, $t3", "$t1 = $t2 + $t3; traps on signed overflow"),
    ("addu $t1, $t2, $t3", "$t1 = $t2 + $t3, no overflow trap"),
    ("addi $t1, $t2, -100", "$t1 = $t2 + immediate; traps on signed overflow"),
    ("addiu $t1, $t2, -100", "$t1 = $t2 + immediate, no overflow trap"),
    ("sub $t1, $t2, $t3", "$t1 = $t2 - $t3; traps on signed overflow"),
    ("subu $t1, $t2, $t3", "$t1 = $t2 - $t3, no overflow trap"),
    ("and $t1, $t2, $t3", "bitwise AND"),
    ("andi $t1, $t2, 0xff", "bitwise AND with a zero-extended immediate"),
    ("or $t1, $t2, $t3", "bitwise OR"),
    ("ori $t1, $t2, 0xff", "bitwise OR with a zero-extended immediate"),
    ("xor $t1, $t2, $t3", "bitwise exclusive OR"),
    ("xori $t1, $t2, 0xff", "exclusive OR with a zero-extended immediate"),
    ("nor $t1, $t2, $t3", "bitwise NOT OR"),
    ("slt $t1, $t2, $t3", "$t1 = 1 if $t2 < $t3 (signed), else 0"),
    ("sltu $t1, $t2, $t3", "$t1 = 1 if $t2 < $t3 (unsigned), else 0"),
    ("slti $t1, $t2, -100", "set if less than immediate (signed)"),
    ("sltiu $t1, $t2, 100", "set if less than sign-extended immediate (unsigned compare)"),
    ("lui $t1, 0x1001", "$t1 = immediate << 16"),
    ("sll $t1, $t2, 10", "shift left logical by a constant"),
    ("srl $t1, $t2, 10", "shift right logical by a constant"),
    ("sra $t1, $t2, 10", "shift right arithmetic (keeps the sign)"),
    ("sllv $t1, $t2, $t3", "shift left logical by $t3 (low 5 bits)"),
    ("srlv $t1, $t2, $t3", "shift right logical by $t3"),
    ("srav $t1, $t2, $t3", "shift right arithmetic by $t3"),
    ("mult $t1, $t2", "hi:lo = $t1 * $t2 (signed 64-bit product)"),
    ("multu $t1, $t2", "hi:lo = $t1 * $t2 (unsigned)"),
    ("mul $t1, $t2, $t3", "$t1 = low 32 bits of $t2 * $t3 (also sets hi:lo)"),
    ("madd $t1, $t2", "hi:lo += $t1 * $t2 (signed)"),
    ("maddu $t1, $t2", "hi:lo += $t1 * $t2 (unsigned)"),
    ("msub $t1, $t2", "hi:lo -= $t1 * $t2 (signed)"),
    ("msubu $t1, $t2", "hi:lo -= $t1 * $t2 (unsigned)"),
    ("div $t1, $t2", "lo = $t1 / $t2, hi = $t1 % $t2 (signed); dividing by zero leaves them unchanged"),
    ("divu $t1, $t2", "unsigned divide into lo and hi"),
    ("mfhi $t1", "$t1 = hi"),
    ("mflo $t1", "$t1 = lo"),
    ("mthi $t1", "hi = $t1"),
    ("mtlo $t1", "lo = $t1"),
    ("clz $t1, $t2", "count leading zero bits"),
    ("clo $t1, $t2", "count leading one bits"),
    ("movz $t1, $t2, $t3", "$t1 = $t2 if $t3 == 0"),
    ("movn $t1, $t2, $t3", "$t1 = $t2 if $t3 != 0"),
    ("movf $t1, $t2, 1", "$t1 = $t2 if FP condition flag 1 is false"),
    ("movt $t1, $t2, 1", "$t1 = $t2 if FP condition flag 1 is true"),
    ("lw $t1, -100($t2)", "load the word at $t2 - 100 (address must be a multiple of 4)"),
    ("lh $t1, -100($t2)", "load a halfword, sign-extended"),
    ("lhu $t1, -100($t2)", "load a halfword, zero-extended"),
    ("lb $t1, -100($t2)", "load a byte, sign-extended"),
    ("lbu $t1, -100($t2)", "load a byte, zero-extended"),
    ("lwl $t1, -100($t2)", "load the left part of an unaligned word"),
    ("lwr $t1, -100($t2)", "load the right part of an unaligned word"),
    ("ll $t1, -100($t2)", "load linked (same as lw here)"),
    ("sw $t1, -100($t2)", "store a word"),
    ("sh $t1, -100($t2)", "store the low halfword"),
    ("sb $t1, -100($t2)", "store the low byte"),
    ("swl $t1, -100($t2)", "store the left part of an unaligned word"),
    ("swr $t1, -100($t2)", "store the right part of an unaligned word"),
    ("sc $t1, -100($t2)", "store conditional: stores and sets $t1 = 1 (always succeeds here)"),
    ("beq $t1, $t2, label", "branch if equal"),
    ("bne $t1, $t2, label", "branch if not equal"),
    ("blez $t1, label", "branch if <= 0"),
    ("bgtz $t1, label", "branch if > 0"),
    ("bltz $t1, label", "branch if < 0"),
    ("bgez $t1, label", "branch if >= 0"),
    ("bltzal $t1, label", "if < 0: $ra = return address, branch"),
    ("bgezal $t1, label", "if >= 0: $ra = return address, branch"),
    ("j label", "jump"),
    ("jal label", "jump and link: $ra = return address"),
    ("jr $t1", "jump to the address in $t1 (jr $ra returns)"),
    ("jalr $t1", "call the address in $t1; $ra = return address"),
    ("syscall", "system call: service number in $v0 (see Syscalls)"),
    ("break", "stop with a runtime error"),
    ("nop", "do nothing"),
    ("add.s $f0, $f1, $f2", "single precision add (also sub.s, mul.s, div.s; .d for double)"),
    ("sqrt.s $f0, $f1", "square root (also abs, neg, mov; .s or .d)"),
    ("cvt.d.s $f2, $f1", "convert between s (single), d (double) and w (32-bit integer)"),
    ("round.w.s $f0, $f1", "round to integer, ties to even (also trunc, ceil, floor; .s or .d)"),
    ("c.eq.s $f0, $f1", "condition flag 0 = ($f0 == $f1) (also c.lt, c.le; optional flag number first)"),
    ("bc1t label", "branch if FP condition flag 0 is true (bc1t 2, label for flag 2)"),
    ("bc1f label", "branch if FP condition flag 0 is false"),
    ("movt.s $f0, $f1, 1", "move if flag 1 is true (also movf, movz/movn with an integer register)"),
    ("mfc1 $t1, $f1", "copy FP register bits to an integer register"),
    ("mtc1 $t1, $f1", "copy integer register bits to an FP register"),
    ("lwc1 $f1, 4($t2)", "load single (also l.s); ldc1 / l.d load a double into an even register"),
    ("swc1 $f1, 4($t2)", "store single (also s.s); sdc1 / s.d store a double"),
];

const PSEUDO: &[(&str, &str)] = &[
    ("li $t1, 100000", "load any 32-bit constant"),
    ("la $t1, label", "load the address of a label"),
    ("lw $t1, label", "load from a label (also label+4 and label($t2); works for every load and store)"),
    ("move $t1, $t2", "copy a register"),
    ("neg $t1, $t2", "$t1 = -$t2"),
    ("not $t1, $t2", "bitwise NOT"),
    ("abs $t1, $t2", "absolute value"),
    ("b label", "unconditional branch"),
    ("beqz $t1, label", "branch if zero"),
    ("bnez $t1, label", "branch if not zero"),
    ("blt $t1, $t2, label", "branch if less than (also bgt, ble, bge; a constant works as second operand)"),
    ("bltu $t1, $t2, label", "unsigned versions: bltu, bgtu, bleu, bgeu"),
    ("seq $t1, $t2, $t3", "$t1 = ($t2 == $t3) (also sne, sge, sgt, sle and unsigned sgeu, sgtu, sleu)"),
    ("rol $t1, $t2, 4", "rotate left (also ror; the amount can be a register)"),
    ("mulu $t1, $t2, $t3", "unsigned multiply, low word in $t1"),
    ("div $t1, $t2, $t3", "$t1 = $t2 / $t3; breaks on division by zero (also divu, rem, remu)"),
    ("addi $t1, $t2, 100000", "immediates of any size work on all ALU instructions and on beq/bne"),
    ("subi $t1, $t2, 100", "subtract an immediate (also subiu)"),
    ("mfc1.d $t0, $f2", "copy a double to $t0 and $t1 (also mtc1.d)"),
];

const DIRECTIVES: &[(&str, &str)] = &[
    (".text", "following lines are instructions (default address 0x00400000)"),
    (".data", "following lines are data (default address 0x10010000)"),
    (".word 1, 2, label", "32-bit words; value:count repeats (.word 0:10)"),
    (".half 1, 2", "16-bit halfwords"),
    (".byte 1, 'a'", "8-bit bytes"),
    (".ascii \"text\"", "string without terminator"),
    (".asciiz \"text\"", "string with a terminating zero byte"),
    (".space 100", "reserve bytes (zero-filled)"),
    (".align 2", "align the next data to 2^n bytes"),
    (".float 1.5", "single precision floats"),
    (".double 1.5", "double precision floats"),
    (".eqv NAME 10", "replace NAME with 10 in the lines that follow"),
    (".globl main", "accepted and ignored"),
];

const SYSCALLS: &[(&str, &str)] = &[
    ("1  print integer", "$a0 = integer"),
    ("2  print float", "$f12 = float"),
    ("3  print double", "$f12 = double"),
    ("4  print string", "$a0 = address of a zero-terminated string"),
    ("5  read integer", "result in $v0"),
    ("6  read float", "result in $f0"),
    ("7  read double", "result in $f0"),
    ("8  read string", "$a0 = buffer, $a1 = size; keeps the newline if it fits"),
    ("9  sbrk", "$a0 = bytes to allocate on the heap; address in $v0"),
    ("10 exit", "end the program"),
    ("11 print character", "$a0 = character"),
    ("12 read character", "result in $v0"),
    ("13 open file", "$a0 = file name, $a1 = 0 read / 1 write / 9 append; descriptor in $v0 (-1 on error)"),
    ("14 read file", "$a0 = descriptor, $a1 = buffer, $a2 = max bytes; count in $v0"),
    ("15 write file", "$a0 = descriptor, $a1 = buffer, $a2 = bytes; count in $v0"),
    ("16 close file", "$a0 = descriptor"),
    ("17 exit with code", "$a0 = exit code"),
    ("30 system time", "milliseconds since 1970: low word in $a0, high in $a1"),
    ("32 sleep", "$a0 = milliseconds"),
    ("34 print hex", "$a0 = integer, printed as 0x00000000"),
    ("35 print binary", "$a0 = integer, 32 binary digits"),
    ("36 print unsigned", "$a0 = integer"),
    ("40 set seed", "$a0 = generator id, $a1 = seed (same numbers as MARS)"),
    ("41 random int", "$a0 = generator id; result in $a0"),
    ("42 random int range", "$a0 = generator id, $a1 = upper bound (exclusive); result in $a0"),
    ("43 random float", "$a0 = generator id; result in $f0, in [0, 1)"),
    ("44 random double", "$a0 = generator id; result in $f0, in [0, 1)"),
];

const SHORTCUTS: &[(&str, &str)] = &[
    ("F3", "Assemble"),
    ("F5", "Go"),
    ("F7", "Step"),
    ("F8", "Backstep"),
    ("F9", "Pause"),
    ("F11", "Stop"),
    ("F12", "Reset"),
    ("⌘N / ⌘O", "New file / Open file (Ctrl on Windows and Linux)"),
    ("⌘S / ⇧⌘S", "Save / Save As"),
];

#[cfg(test)]
mod tests {
    use super::*;

    /// Mnemonic, wires that must be lit, wires that must not, values on wires, control signals.
    type Case = (&'static str, &'static [&'static str], &'static [&'static str], &'static [(&'static str, &'static str)], &'static str);

    /// Steps once per case and checks what the datapath shows.
    fn check(s: &mut Sim, cases: &[Case]) {
        let mut out = Vec::new();
        for (m, lit, unlit, values, sig) in cases {
            s.step(&mut out);
            let v = s.datapath_view().unwrap();
            let r = datapath::route(&v);
            let at = format!("step {} ({m})", s.steps);
            assert_eq!(v.flow.mnemonic, *m, "{at}");
            for w in *lit {
                assert!(r.contains(w), "{at}: {w} should be lit, lit = {r:?}");
            }
            for w in *unlit {
                assert!(!r.contains(w), "{at}: {w} should not be lit");
            }
            for (w, want) in *values {
                assert_eq!(datapath::value(w, &v).as_deref(), Some(*want), "{at}: value on {w}");
            }
            if !sig.is_empty() {
                assert_eq!(rmars::flow::signals(&v.flow).join(" "), *sig, "{at}: signals");
            }
        }
    }

    /// A real program through the pipeline: a load-use stall, forwarding and a taken branch.
    #[test]
    fn pipeline_from_executed_program() {
        let src = "
                .data
        x:      .word 4
                .text
                la   $s0, x
                lw   $t0, 0($s0)
                add  $t1, $t0, $t0
                bne  $t1, $zero, done
                nop
        done:   addi $t2, $t1, 1
        ";
        let mut s = Sim::new(asm::assemble(src, "t").unwrap(), src, false);
        let mut out = Vec::new();
        while s.step(&mut out).is_none() {}
        let code = s.pipeline_code();
        let mnemonics: Vec<&str> = code.iter().map(|c| mnemonic(s.cpu.mem.word(c.pc))).collect();
        assert_eq!(mnemonics, ["lui", "ori", "lw", "add", "bne", "addi"]);
        let t = pipeline::schedule(&code, true);
        assert_eq!(t.stalls(3), 1, "add waits one cycle for the lw");
        assert!(t.forwards.iter().any(|f| f.from == 2 && f.to == 3 && f.stage == 4), "lw → add from MEM/WB");
        assert!(t.forwards.iter().any(|f| f.from == 0 && f.to == 1), "lui → ori through $at");
        assert_eq!(t.flushes.len(), 2, "the taken bne flushes two fetches");
        assert_eq!(t.flushes[0].pc, code[4].pc + 4);
        assert_eq!(t.in_stage(2, t.at[5][2]).map(|x| x.0), Some(5));
        let slow = pipeline::schedule(&code, false);
        assert!(slow.cycles > t.cycles, "without forwarding it takes longer");
    }

    /// The less common routes: link on a branch, madd, unaligned loads, the FP unit.
    #[test]
    fn datapath_less_common_instructions() {
        let src = "
                .data
        x:      .word 0x11223344, 0x55667788
                .text
                li   $t0, -2
                li   $t1, 3
                bltzal $t0, g
                nop
        g:      madd $t0, $t1
                la   $s0, x
                lwl  $t2, 4($s0)
                lwr  $t2, 1($s0)
                mtc1 $t1, $f4
                cvt.s.w $f4, $f4
                c.lt.s $f4, $f4
                bc1t g
                mfc1 $t3, $f4
                mov.s $f12, $f4
                li   $v0, 2
                syscall
        ";
        let mut s = Sim::new(asm::assemble(src, "t").unwrap(), src, false);
        let cases: &[Case] = &[
            ("addiu", &[], &[], &[("wb", "-2")], ""),
            ("addiu", &[], &[], &[("wb", "3")], ""),
            ("bltzal", &["rs", "d1", "zero", "taken", "pc4_wb", "wb", "regdst_wr"], &["rt", "d2", "alusrc_alu"], &[("regdst_wr", "$ra"), ("wb", "0x0040000c"), ("next", "0x00400010")], "$ra 0 PC+4 1 0 0 1 0 01"),
            ("madd", &["hilo", "d1", "d2"], &["wb", "alu_wb"], &[("hilo", "hi -1 · lo -6")], "X 0 X 0 0 0 0 0 10"),
            ("lui", &[], &[], &[], ""),
            ("ori", &[], &[], &[], ""),
            ("lwl", &["alu_dm", "dm_wb", "wb", "rt_dst"], &["d2_dm"], &[("alu_dm", "0x10010004")], "0 1 1 1 1 0 0 0 00"),
            ("lwr", &["alu_dm", "dm_wb", "wb"], &["d2_dm"], &[("alu_dm", "0x10010001")], ""),
            ("mtc1", &["rf_cop", "cop"], &["wb"], &[], ""),
            ("cvt.s.w", &["cop"], &["rf_cop", "wb"], &[], ""),
            ("c.lt.s", &["cop"], &["rf_cop", "rs", "wb"], &[], "X X X 0 0 0 0 0 XX"),
            ("bc1t", &["cop", "badd", "ext_sh"], &["rs", "d1", "zero", "taken"], &[("zero", "not taken")], "X 0 X 0 0 0 1 0 01"),
            ("mfc1", &["rf_cop", "cop"], &["alu_wb"], &[], "X X X 1 0 0 0 0 XX"),
            ("mov.s", &["cop"], &["rf_cop"], &[], ""),
            ("addiu", &[], &[], &[], ""),
            ("syscall", &["rf_os", "cop"], &["os_wb", "wb"], &[], ""),
        ];
        check(&mut s, cases);
        assert_eq!(s.cpu.regs[10], 0x8811_2233, "lwl + lwr load the unaligned word at address 1");
        assert_eq!(s.cpu.regs[11], 3.0f32.to_bits(), "mfc1 reads the converted float");
    }

    /// Runs one instruction of each kind and checks, for every step, the mnemonic, the wires
    /// that must and must not light up, the values on some wires and the control signals.
    #[test]
    fn datapath_routes_values_provenance_and_back() {
        let src = "
                .data
        x:      .word 7
                .text
                li   $t0, 5
                li   $t1, 3
                add  $t2, $t0, $t1
                ori  $t3, $zero, 0xffff
                sll  $t4, $t1, 2
                la   $s0, x
                lw   $t5, 0($s0)
                sw   $t2, 4($s0)
                beq  $t0, $t1, end
                bne  $t0, $t1, skip
                nop
        skip:   mult $t0, $t1
                mflo $t6
                jal  f
                mtc1 $t0, $f0
                cvt.s.w $f0, $f0
                swc1 $f0, 8($s0)
                lwc1 $f2, 8($s0)
                li   $v0, 5
                syscall
                j    end
        f:      jr   $ra
        end:    nop
        ";
        let mut s = Sim::new(asm::assemble(src, "t").unwrap(), src, false);
        s.input = Cursor::new(b"42\n".to_vec());
        let cases: &[Case] = &[
            ("addiu", &["rs", "imm", "ext_mux", "alusrc_alu", "rt_dst", "alu_wb", "wb", "regdst_wr"], &["rd", "d2", "alu_dm", "dm_wb"], &[("wb", "5"), ("regdst_wr", "$t0"), ("alusrc_alu", "5")], "0 1 0 1 0 0 0 0 00"),
            ("addiu", &[], &[], &[("wb", "3")], ""),
            ("add", &["rs", "rt", "d1", "d2", "rd", "alu_wb", "wb"], &["imm", "ext_mux", "alu_dm"], &[("d1", "5"), ("d2", "3"), ("alu_wb", "8"), ("regdst_wr", "$t2")], "1 0 0 1 0 0 0 0 10"),
            ("ori", &["imm", "ext_mux"], &["rd"], &[("imm", "0xffff"), ("alusrc_alu", "0xffff"), ("wb", "65535")], "0 1 0 1 0 0 0 0 11"),
            ("sll", &["shamt", "rt", "d2", "rd"], &["rs", "d1", "imm"], &[("shamt", "2"), ("wb", "12")], "1 0 0 1 0 0 0 0 10"),
            ("lui", &["imm", "rt_dst"], &["rs", "d1"], &[("imm", "0x1001"), ("wb", "0x10010000")], ""),
            ("ori", &[], &[], &[("wb", "0x10010000")], ""),
            ("lw", &["alu_dm", "dm_wb", "wb", "rt_dst"], &["d2_dm", "alu_wb", "rd"], &[("alu_dm", "0x10010000"), ("dm_wb", "7"), ("wb", "7")], "0 1 1 1 1 0 0 0 00"),
            ("sw", &["alu_dm", "d2_dm", "rt", "d2"], &["wb", "dm_wb", "regdst_wr", "alu_wb"], &[("d2_dm", "8"), ("alu_dm", "0x10010004")], "X 1 X 0 0 1 0 0 00"),
            ("beq", &["zero", "badd", "rt", "d2", "ext_sh", "sh_badd"], &["taken", "wb", "alu_dm"], &[("zero", "not taken"), ("next", "0x00400028")], "X 0 X 0 0 0 1 0 01"),
            ("bne", &["taken", "badd"], &["wb"], &[("zero", "taken"), ("next", "0x00400030")], ""),
            ("mult", &["hilo", "d1", "d2"], &["wb", "alu_wb"], &[("hilo", "hi 0 · lo 15")], "X 0 X 0 0 0 0 0 10"),
            ("mflo", &["hilo_wb", "wb", "rd"], &["hilo", "alu_wb"], &[("wb", "15"), ("regdst_wr", "$t6")], "1 X HI/LO 1 0 0 0 0 XX"),
            ("jal", &["target", "pc4_wb", "wb", "regdst_wr"], &["rs", "alu_wb"], &[("regdst_wr", "$ra"), ("wb", "0x0040003c")], "$ra X PC+4 1 0 0 0 1 XX"),
            ("jr", &["jr", "rs", "d1"], &["wb", "target"], &[("next", "0x0040003c")], "X X X 0 0 0 0 1 XX"),
            ("mtc1", &["rf_cop", "cop"], &["wb", "alu_wb"], &[], ""),
            ("cvt.s.w", &["cop"], &["rf_cop", "rs", "d1", "wb"], &[], ""),
            ("swc1", &["cop_dm", "alu_dm"], &["d2_dm", "d2", "wb"], &[("cop_dm", "0x40a00000"), ("alu_dm", "0x10010008")], ""),
            ("lwc1", &["dm_cop", "alu_dm"], &["dm_wb", "wb"], &[("dm_cop", "0x40a00000")], ""),
            ("addiu", &[], &[], &[("wb", "5")], ""),
            ("syscall", &["rf_os", "os_wb"], &["wb", "alu_wb"], &[("os_wb", "42")], ""),
            ("j", &["target"], &["pc4_wb", "wb", "rs"], &[], "X X X 0 0 0 0 1 XX"),
            ("nop", &[], &["rs", "rt", "wb", "alu_wb"], &[], ""),
        ];
        check(&mut s, cases);
        // Provenance: $t2 comes from the add (step 3), which read $t0 and $t1 from steps 1 and 2.
        assert_eq!(s.writer.get(&Loc::Reg(10)), Some(&3));
        assert_eq!(s.snap(3).unwrap().reads, vec![(Loc::Reg(8), Some(1)), (Loc::Reg(9), Some(2))]);
        assert_eq!(s.snap(8).unwrap().reads[1], (Loc::Mem(0x1001_0000), None));
        assert_eq!(s.writer.get(&Loc::Mem(0x1001_0004)), Some(&9));
        assert!(s.snap(9).unwrap().effects.contains(&(Loc::Mem(0x1001_0004), 0, 8)));
        assert_eq!(s.writer.get(&Loc::Reg(2)), Some(&21));
        // A value edited by hand says so.
        s.writer.insert(Loc::Reg(10), BY_HAND);
        assert_eq!(origin_line(&s, Loc::Reg(10)), "Edited by hand");
        s.writer.insert(Loc::Reg(10), 3);
        // Back all the way restores registers, memory and the provenance map.
        while !s.history.is_empty() {
            s.backstep();
        }
        assert_eq!(s.steps, 0);
        assert!(s.writer.is_empty());
        assert_eq!(s.cpu.regs[10], 0);
        assert_eq!(s.cpu.mem.word(0x1001_0004), 0);
        assert!(s.datapath_view().is_none());
    }
}
