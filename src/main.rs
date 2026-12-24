use rmars::asm::{self, REG_NAMES, TEXT_BASE};
use rmars::cpu::Cpu;
use std::io::{BufWriter, Write};
use std::process::ExitCode;

#[cfg(feature = "gui")]
mod datapath;
#[cfg(feature = "gui")]
mod gui;

const USAGE: &str = "usage: rmars                     open the graphical editor and simulator
       rmars [options] <file.asm>  assemble and run from the command line

  --dump      assemble only; print the text segment as hex words
  --regs      print the registers when the program ends
  --steps N   stop after N instructions";

fn main() -> ExitCode {
    #[cfg(feature = "gui")]
    if std::env::args().len() == 1 {
        return match gui::run() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("rmars: {e}");
                ExitCode::FAILURE
            }
        };
    }
    let (mut dump, mut regs, mut steps, mut file) = (false, false, u64::MAX, None);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--dump" => dump = true,
            "--regs" => regs = true,
            "--steps" => match args.next().and_then(|n| n.parse().ok()) {
                Some(n) => steps = n,
                None => return usage(),
            },
            _ if file.is_none() && !a.starts_with('-') => file = Some(a),
            _ => return usage(),
        }
    }
    let Some(file) = file else { return usage() };
    let src = match asm::read_source(&file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("rmars: {file}: {e}");
            return ExitCode::from(2);
        }
    };
    let prog = match asm::assemble(&src, &file) {
        Ok(p) => p,
        Err(errors) => {
            for e in errors {
                eprintln!("{e}");
            }
            eprintln!("Processing terminated due to errors.");
            return ExitCode::from(2);
        }
    };

    let mut out = BufWriter::new(std::io::stdout().lock());
    if dump {
        for a in (TEXT_BASE..prog.text_end).step_by(4) {
            writeln!(out, "{:08x}", prog.mem.word(a)).unwrap();
        }
        return ExitCode::SUCCESS;
    }

    let mut cpu = Cpu::new(prog.mem, prog.text_end);
    let mut inp = std::io::stdin().lock();
    let mut code = 0;
    let mut n = 0;
    loop {
        if n == steps {
            out.flush().unwrap();
            eprintln!("\nProgram terminated when maximum step limit {steps} reached.");
            break;
        }
        n += 1;
        match cpu.step(&mut inp, &mut out) {
            Ok(None) => {}
            Ok(Some(c)) => {
                code = c;
                break;
            }
            Err(f) => {
                out.flush().unwrap();
                let line = prog.lines.get(&f.pc).map_or(String::new(), |l| format!(" line {l}"));
                eprintln!("\nError in {file}{line}: Runtime exception at 0x{:08x}: {}", f.pc, f.msg);
                code = 1;
                break;
            }
        }
    }
    if regs {
        writeln!(out).unwrap();
        for (k, name) in REG_NAMES.iter().enumerate() {
            writeln!(out, "${name:<5}0x{:08x}", cpu.regs[k]).unwrap();
        }
        for (name, v) in [("pc", cpu.pc), ("hi", cpu.hi), ("lo", cpu.lo)] {
            writeln!(out, "{name:<6}0x{v:08x}").unwrap();
        }
    }
    out.flush().unwrap();
    ExitCode::from(code as u8)
}

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}
