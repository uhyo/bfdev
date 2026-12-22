mod cann;
mod check;
mod fast;
mod machine;
mod prove;
mod snapshot;
mod source;
mod step;
mod testing;

use clap::{Args, Parser, Subcommand};
use fast::{compile, Exec, Halt};
use machine::{Config, Fault, Machine, Overflow};
use serde_json::{json, Value};
use snapshot::{render, snapshot, Window};
use source::{parse_cond, Cond, OpKind, Program, Severity};
use std::collections::{HashMap, HashSet};
use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::exit;

const EXIT_OK: i32 = 0;
const EXIT_FAULT: i32 = 1;
const EXIT_LIMIT: i32 = 3;
const EXIT_TEST_FAIL: i32 = 4;
const EXIT_INVALID: i32 = 5;
const EXIT_UNPROVED: i32 = 6;

/// A development environment for writing Brainf*ck directly.
///
/// Deterministic, non-interactive commands with optional JSON output (--json).
/// Exit codes: 0 ok, 1 runtime error, 2 usage error, 3 limit reached
/// (steps/timeout/output), 4 test or proof failure, 5 invalid program,
/// 6 a contract could not be proved either way.
///
/// New here? `bfdev guide` prints a short handbook for writing programs.
#[derive(Parser)]
#[command(name = "bfdev", version)]
struct Cli {
    /// Print machine-readable JSON instead of text.
    #[arg(long, global = true)]
    json: bool,
    #[command(subcommand)]
    cmd: Command,
}

#[derive(Args, Clone, Default)]
struct Sem {
    /// Cell width in bits: 8, 16 or 32 [default: 8]
    #[arg(long)]
    cells: Option<u32>,
    /// Cell overflow: wrap or error [default: wrap]
    #[arg(long)]
    overflow: Option<String>,
    /// Value read at end of input: zero, keep or max [default: zero]
    #[arg(long)]
    eof: Option<String>,
    /// Moving left of cell 0: error or allow [default: error]
    #[arg(long)]
    negative: Option<String>,
    /// Maximum number of tape cells [default: 16777216]
    #[arg(long)]
    tape_limit: Option<usize>,
    /// Stop after this many BF commands.
    #[arg(long)]
    max_steps: Option<u64>,
    /// Wall-clock limit in seconds, 0 = none [default: 10]
    #[arg(long)]
    timeout: Option<f64>,
    /// Maximum output bytes [default: 1048576]
    #[arg(long)]
    max_output: Option<usize>,
    /// Ignore {...} assertions.
    #[arg(long)]
    no_asserts: bool,
}

#[derive(Args, Clone, Default)]
struct Io {
    /// Program input. Escapes: \n \t \r \0 \\ \xHH. Without any input option the program sees EOF.
    #[arg(long, short = 'i')]
    input: Option<String>,
    /// Read program input from a file.
    #[arg(long)]
    input_file: Option<PathBuf>,
    /// Read program input from stdin.
    #[arg(long)]
    stdin: bool,
    /// Initial tape values from cell 0, e.g. "5,0,3".
    #[arg(long)]
    tape: Option<String>,
    /// Initial pointer position.
    #[arg(long, default_value_t = 0, allow_negative_numbers = true)]
    ptr: i64,
}

#[derive(Args, Clone)]
struct View {
    /// Show this many cells on each side of the pointer [default: 8]
    #[arg(long)]
    around: Option<i64>,
    /// Show tape cells START:END (inclusive).
    #[arg(long)]
    window: Option<String>,
    /// In text output, list every {layout} name, not only fixed names and those of the latest mark.
    #[arg(long)]
    all_names: bool,
}

#[derive(Subcommand)]
enum Command {
    /// Static checks: brackets, annotations, lints, static pointer tracking.
    Check {
        file: PathBuf,
        /// Hide diagnostics with this code, e.g. cancelling-ops (repeatable).
        #[arg(long)]
        allow: Vec<String>,
        /// Also list every loop with its entry position and net pointer movement.
        #[arg(long)]
        loops: bool,
    },
    /// Print the source with the statically known pointer position of each line.
    ///
    /// Positions are numbers, `F+3` (relative to a `{mark F}`), `L12+3` (relative to
    /// where the loop on line 12 started this iteration) or `?`.
    Annotate {
        file: PathBuf,
        /// Also show each line's commands run-length encoded, e.g. `29- 2>`.
        #[arg(long)]
        rle: bool,
    },
    /// Run a program. Program output goes to stdout; problems are reported on stderr.
    Run {
        file: PathBuf,
        #[command(flatten)]
        sem: Sem,
        #[command(flatten)]
        io: Io,
        #[command(flatten)]
        view: View,
        /// Dump the state at each `#` marker (stderr, or "markers" in JSON).
        #[arg(long)]
        dump_markers: bool,
    },
    /// Run until a breakpoint, a `#` marker, a step count or a condition, and dump the state.
    Debug {
        file: PathBuf,
        #[command(flatten)]
        sem: Sem,
        #[command(flatten)]
        io: Io,
        #[command(flatten)]
        view: View,
        /// Breakpoint at LINE, LINE:COL, or the lines whose `//` comment contains the given text (repeatable). Stops before that command runs.
        #[arg(long = "break", short = 'b')]
        breaks: Vec<String>,
        /// Report from the Nth stop on (counting breakpoints, markers and conditions).
        #[arg(long, default_value_t = 1)]
        hit: u64,
        /// Stop when exactly this many commands have run.
        #[arg(long)]
        until_step: Option<u64>,
        /// Stop when a condition becomes true, e.g. "c==10", "p>=5", "@3!=0", "out>=4", "a+b>9" (repeatable).
        #[arg(long = "when")]
        when: Vec<String>,
        /// How many stops to report before giving up.
        #[arg(long, default_value_t = 1)]
        stops: usize,
        /// Do not stop at `#` markers.
        #[arg(long)]
        no_markers: bool,
    },
    /// Print an execution trace, one line per command (JSON Lines with --json).
    ///
    /// Each line shows the step number, the position, the command, and the pointer
    /// and current cell *after* the command ran.
    Trace {
        file: PathBuf,
        #[command(flatten)]
        sem: Sem,
        #[command(flatten)]
        io: Io,
        /// Only print commands after this many steps.
        #[arg(long, default_value_t = 0)]
        from_step: u64,
        /// Maximum number of lines to print.
        #[arg(long, default_value_t = 200)]
        limit: usize,
        /// Only print commands on lines START:END.
        #[arg(long)]
        lines: Option<String>,
    },
    /// Run and report where the steps go: hottest loops and lines.
    Profile {
        file: PathBuf,
        #[command(flatten)]
        sem: Sem,
        #[command(flatten)]
        io: Io,
        /// How many loops and lines to list.
        #[arg(long, default_value_t = 10)]
        top: usize,
    },
    /// Run test cases from *.bftest.toml files or directories.
    Test {
        paths: Vec<PathBuf>,
        /// Only run cases whose name contains this text.
        #[arg(long)]
        filter: Option<String>,
    },
    /// Prove each {requires ...} ... {ensures ...} contract for every input.
    ///
    /// Small contracts are proved by running every input the requires allows
    /// (exhaustive); larger ones with an SMT solver (z3), using each loop's
    /// {invariant ...}. The code may only touch the cells the contract names.
    Prove {
        files: Vec<PathBuf>,
        /// auto (exhaustive when it fits in --max-cases, else smt), exhaustive or smt.
        #[arg(long, default_value = "auto")]
        method: String,
        /// Only the contract whose {requires} is on this line.
        #[arg(long)]
        line: Option<u32>,
        /// Most inputs the exhaustive method will try for one contract.
        #[arg(long, default_value_t = 1 << 20)]
        max_cases: u64,
        /// Step limit for one input of the exhaustive method.
        #[arg(long, default_value_t = 1_000_000)]
        max_steps: u64,
        /// Seconds the exhaustive method may spend on one contract.
        #[arg(long, default_value_t = 60.0)]
        timeout: f64,
        /// SMT solver command that reads SMT-LIB 2 on stdin [default: $BFDEV_SOLVER or "z3 -in -t:<ms>" from --smt-timeout]
        #[arg(long)]
        solver: Option<String>,
        /// Seconds z3 may spend on one condition (for the default solver command). A
        /// condition it gives up on is tried once more in a fresh solver.
        #[arg(long, default_value_t = 20.0)]
        smt_timeout: f64,
        /// Write each contract's SMT-LIB script to this directory.
        #[arg(long)]
        emit_smt: Option<PathBuf>,
        /// Prove every contract again, even one proved in an earlier run with the
        /// same code, contract and settings (kept in $BFDEV_CACHE, else
        /// ~/.cache/bfdev/proofs; BFDEV_CACHE=off turns that off).
        #[arg(long)]
        no_cache: bool,
        /// Cell width in bits: 8, 16 or 32 [default: 8]
        #[arg(long)]
        cells: Option<u32>,
        /// Cell overflow: wrap or error [default: wrap]
        #[arg(long)]
        overflow: Option<String>,
    },
    /// Suggest {invariant ...} conditions for loops inside contracts.
    ///
    /// Runs sampled inputs to learn how the cells relate each time the loop is
    /// tested, adds conditions taken from the ensures, keeps those that hold on the
    /// samples and that the SMT solver can carry from one pass to the next, and
    /// prints the smallest set with which the contract proves. The file is not
    /// changed.
    Suggest {
        file: PathBuf,
        /// Only this line: a contract's {requires} (its loops without an
        /// invariant), or a loop's `[` (that loop, replacing its invariant).
        #[arg(long)]
        line: Option<u32>,
        /// Seconds to spend on one loop.
        #[arg(long, default_value_t = 300.0)]
        timeout: f64,
        /// SMT solver command [default: $BFDEV_SOLVER or "z3 -in -t:<ms>" from --smt-timeout]
        #[arg(long)]
        solver: Option<String>,
        /// Seconds z3 may spend on one condition.
        #[arg(long, default_value_t = 10.0)]
        smt_timeout: f64,
        /// Cell width in bits: 8, 16 or 32 [default: 8]
        #[arg(long)]
        cells: Option<u32>,
        /// Cell overflow: wrap or error [default: wrap]
        #[arg(long)]
        overflow: Option<String>,
    },
    /// Print a short handbook for writing programs with bfdev.
    ///
    /// Without a topic, the whole guide: workflow, syntax, assertions, tests,
    /// debugging, proofs, pitfalls and an example. It matches this version of bfdev.
    Guide {
        /// One section: workflow, syntax, assertions, tests, debug, prove, pitfalls or example.
        topic: Option<String>,
    },
    /// Remove comments, annotations and markers, leaving portable BF.
    Strip {
        file: PathBuf,
        /// Keep line breaks.
        #[arg(long)]
        keep_lines: bool,
        /// Keep `#` markers.
        #[arg(long)]
        keep_markers: bool,
    },
}

fn die(json: bool, code: i32, msg: &str) -> ! {
    if json {
        println!("{}", json!({"status": "usage_error", "message": msg}));
    } else {
        eprintln!("bfdev: {msg}");
    }
    exit(code)
}

fn load(file: &PathBuf, json: bool) -> Program {
    let src = std::fs::read_to_string(file).unwrap_or_else(|e| die(json, 2, &format!("cannot read {}: {e}", file.display())));
    Program::parse(&file.display().to_string(), &src)
}

fn print_diag_text(p: &Program, d: &source::Diag) {
    let sev = match d.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Info => "info",
    };
    eprintln!("{}:{}:{}: {sev}[{}]: {}", p.name, d.line, d.col, d.code, d.message);
    if let Some(r) = d.related {
        eprintln!("  related: {}:{}:{}", p.name, r.line, r.col);
    }
}

/// Exit with code 5 if the program does not parse.
fn require_valid(p: &Program, json: bool) {
    if !p.has_errors() {
        return;
    }
    let errs: Vec<_> = p.diags.iter().filter(|d| d.severity == Severity::Error).collect();
    if json {
        println!("{}", json!({"status": "invalid", "file": p.name, "diagnostics": errs}));
    } else {
        for d in errs {
            print_diag_text(p, d);
        }
    }
    exit(EXIT_INVALID)
}

fn unescape(s: &str) -> Vec<u8> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'\\' && i + 1 < b.len() {
            let simple = match b[i + 1] {
                b'n' => Some(b'\n'),
                b't' => Some(b'\t'),
                b'r' => Some(b'\r'),
                b'0' => Some(0),
                b'\\' => Some(b'\\'),
                _ => None,
            };
            if let Some(v) = simple {
                out.push(v);
                i += 2;
                continue;
            }
            if b[i + 1] == b'x' && i + 3 < b.len() {
                if let Some(v) = std::str::from_utf8(&b[i + 2..i + 4]).ok().and_then(|h| u8::from_str_radix(h, 16).ok()) {
                    out.push(v);
                    i += 4;
                    continue;
                }
            }
        }
        out.push(b[i]);
        i += 1;
    }
    out
}

fn setup(p: &Program, sem: &Sem, io: &Io, json: bool) -> Machine {
    let mut cfg = Config::default();
    let mut apply = |k: &str, v: &str| cfg.set(k, v).unwrap_or_else(|e| die(json, 2, &e));
    for (k, v, _) in &p.pragmas {
        apply(k, v);
    }
    if let Some(v) = sem.cells {
        apply("cells", &v.to_string());
    }
    if let Some(v) = &sem.overflow {
        apply("overflow", v);
    }
    if let Some(v) = &sem.eof {
        apply("eof", v);
    }
    if let Some(v) = &sem.negative {
        apply("negative", v);
    }
    if let Some(v) = sem.tape_limit {
        apply("tape_limit", &v.to_string());
    }
    if let Some(v) = sem.max_steps {
        apply("max_steps", &v.to_string());
    }
    if let Some(v) = sem.timeout {
        apply("timeout", &v.to_string());
    }
    if let Some(v) = sem.max_output {
        apply("max_output", &v.to_string());
    }
    if sem.no_asserts {
        cfg.asserts = false;
    }
    let input = if let Some(s) = &io.input {
        unescape(s)
    } else if let Some(f) = &io.input_file {
        std::fs::read(f).unwrap_or_else(|e| die(json, 2, &format!("cannot read {}: {e}", f.display())))
    } else if io.stdin {
        let mut v = Vec::new();
        std::io::stdin().read_to_end(&mut v).unwrap_or_else(|e| die(json, 2, &format!("cannot read stdin: {e}")));
        v
    } else {
        Vec::new()
    };
    let mut m = Machine::new(cfg, input);
    m.names = p.names();
    let cells: Vec<u32> = match &io.tape {
        Some(t) if !t.trim().is_empty() => t
            .split(',')
            .map(|x| x.trim().parse::<u32>().unwrap_or_else(|_| die(json, 2, &format!("bad --tape value `{x}`"))))
            .collect(),
        _ => Vec::new(),
    };
    m.set_initial(&cells, io.ptr).unwrap_or_else(|e| die(json, 2, &e));
    m
}

fn window(view: &View, json: bool) -> Window {
    snapshot::ALL_NAMES.store(view.all_names, std::sync::atomic::Ordering::Relaxed);
    Window::parse(view.around, view.window.as_deref()).unwrap_or_else(|e| die(json, 2, &e))
}

fn status_of(h: &Halt) -> (&'static str, i32) {
    match h {
        Halt::Fault(f) if f.is_limit() => ("limit", EXIT_LIMIT),
        Halt::Fault(_) => ("error", EXIT_FAULT),
        _ => ("halt", EXIT_OK),
    }
}

fn wrap(m: &Machine) -> bool {
    m.cfg.overflow == Overflow::Wrap
}

fn cmd_check(file: &PathBuf, allow: &[String], show_loops: bool, json: bool) -> i32 {
    let p = load(file, json);
    let a = check::analyze(&p, 0, allow);
    let errors = a.diags.iter().filter(|d| d.severity == Severity::Error).count();
    let warnings = a.diags.iter().filter(|d| d.severity == Severity::Warning).count();
    if json {
        println!(
            "{}",
            serde_json::to_string(&{
                let mut v = json!({
                    "file": p.name, "ok": errors == 0, "errors": errors, "warnings": warnings,
                    "diagnostics": a.diags, "stats": a.stats,
                });
                if show_loops {
                    v["loops"] = serde_json::to_value(&a.loops).unwrap();
                }
                v
            })
            .unwrap()
        );
    } else {
        for d in &a.diags {
            print_diag_text(&p, d);
        }
        if show_loops {
            for l in &a.loops {
                let net = match l.net {
                    Some(0) => "balanced".to_string(),
                    Some(n) => format!("moves {n:+} per iteration"),
                    None => "net movement unknown".to_string(),
                };
                let lab = if l.label.is_empty() { String::new() } else { format!("  // {}", l.label) };
                println!("loop {}:{} entry p={}: {net}{lab}", l.line, l.col, l.entry.as_deref().unwrap_or("?"));
            }
        }
        println!(
            "{}: {} error(s), {} warning(s); {} commands, {} loops (max depth {}), {} assertions",
            p.name, errors, warnings, a.stats.commands, a.stats.loops, a.stats.max_depth, a.stats.assertions
        );
    }
    if errors > 0 { EXIT_INVALID } else { EXIT_OK }
}

fn rle(p: &Program, line: u32) -> String {
    let mut parts: Vec<(char, usize)> = Vec::new();
    for op in p.ops.iter().filter(|o| o.pos.line == line) {
        if let OpKind::Cmd(c) = op.kind {
            match parts.last_mut() {
                Some((ch, n)) if *ch == c.ch() => *n += 1,
                _ => parts.push((c.ch(), 1)),
            }
        }
    }
    parts.iter().map(|(c, n)| if *n == 1 { c.to_string() } else { format!("{n}{c}") }).collect::<Vec<_>>().join(" ")
}

fn cmd_annotate(file: &PathBuf, show_rle: bool, json: bool) -> i32 {
    let p = load(file, json);
    require_valid(&p, json);
    let a = check::analyze(&p, 0, &[]);
    let by_line: HashMap<u32, &check::LinePtr> = a.lines.iter().map(|l| (l.line, l)).collect();
    let f = |v: &Option<String>| v.clone().unwrap_or_else(|| "?".into());
    let width = a.lines.iter().flat_map(|l| [f(&l.start), f(&l.end)]).map(|s| s.len()).max().unwrap_or(1);
    if json {
        let rows: Vec<Value> = p
            .lines
            .iter()
            .enumerate()
            .map(|(i, text)| {
                let l = by_line.get(&(i as u32 + 1));
                let mut v = json!({"line": i + 1, "start": l.and_then(|x| x.start.clone()), "end": l.and_then(|x| x.end.clone()), "text": text});
                if show_rle {
                    v["rle"] = Value::from(rle(&p, i as u32 + 1));
                }
                v
            })
            .collect();
        println!("{}", serde_json::to_string(&json!({"file": p.name, "lines": rows})).unwrap());
    } else {
        let mut out = std::io::BufWriter::new(std::io::stdout().lock());
        let w = 2 * width + 4;
        for (i, text) in p.lines.iter().enumerate() {
            let line = i as u32 + 1;
            let gutter = match by_line.get(&line) {
                Some(l) if l.start == l.end => format!("p={}", f(&l.start)),
                Some(l) => format!("p={}..{}", f(&l.start), f(&l.end)),
                None => String::new(),
            };
            let _ = writeln!(out, "{line:>5} {gutter:<w$}| {text}");
            if show_rle && by_line.contains_key(&line) {
                let _ = writeln!(out, "{:>5} {:<w$}|   ({})", "", "", rle(&p, line));
            }
        }
    }
    EXIT_OK
}

fn cmd_run(file: &PathBuf, sem: &Sem, io: &Io, view: &View, dump_markers: bool, json: bool) -> i32 {
    let p = load(file, json);
    require_valid(&p, json);
    let mut m = setup(&p, sem, io, json);
    let win = window(view, json);
    let ir = compile(&p, wrap(&m), m.cfg.negative, &HashSet::new());
    let mut ex = Exec::new(ir, m.cfg.timeout, false);
    let mut markers = Vec::new();
    let mut resume = false;
    let halt = loop {
        let h = ex.run::<false>(&mut m, &p, dump_markers, resume);
        resume = true;
        match h {
            Halt::Marker => {
                let s = snapshot(&p, &m, ex.pc(), "marker", None, None, win);
                if json {
                    if markers.len() < 100 {
                        markers.push(s);
                    }
                } else {
                    eprintln!("{}", render(&s, &p.name));
                }
            }
            other => break other,
        }
    };
    let (status, code) = status_of(&halt);
    let fault = if let Halt::Fault(f) = &halt { Some(f) } else { None };
    let snap = snapshot(&p, &m, ex.pc(), status, None, fault, win);
    if json {
        let mut v = json!({
            "status": status,
            "steps": m.steps,
            "output": snapshot::escape_bytes(&m.out),
            "output_len": m.out.len(),
            "input_consumed": m.inpos,
            "state": snap,
        });
        if let Some(f) = fault {
            v["error"] = snapshot::fault_json(f);
        }
        if dump_markers {
            v["markers"] = serde_json::to_value(&markers).unwrap();
        }
        println!("{}", serde_json::to_string(&v).unwrap());
    } else {
        let mut so = std::io::stdout().lock();
        let _ = so.write_all(&m.out);
        let _ = so.flush();
        if let Some(f) = fault {
            if !m.out.is_empty() && !m.out.ends_with(b"\n") {
                eprintln!();
            }
            let _ = f;
            eprint!("{}", render(&snap, &p.name));
        }
    }
    code
}

struct Stop {
    reason: &'static str,
    detail: Option<String>,
}

#[allow(clippy::too_many_arguments)]
/// Why `debug` stopped nowhere before the program ended, if it did not.
fn missed(breaks: &[String], when: &[String], hits: u64, hit: u64, none_shown: bool) -> Option<String> {
    if !none_shown || (breaks.is_empty() && when.is_empty()) {
        return None;
    }
    let mut parts = Vec::new();
    if hits == 0 {
        if !breaks.is_empty() {
            parts.push(format!("never reached --break {}", breaks.join(", ")));
        }
        if !when.is_empty() {
            parts.push(format!("--when {} never became true", when.join(", ")));
        }
    } else {
        parts.push(format!("stopped {hits} time(s), fewer than --hit {hit}"));
    }
    Some(parts.join("; "))
}

fn cmd_debug(
    file: &PathBuf,
    sem: &Sem,
    io: &Io,
    view: &View,
    breaks: &[String],
    hit: u64,
    until_step: Option<u64>,
    when: &[String],
    stops: usize,
    no_markers: bool,
    json: bool,
) -> i32 {
    let p = load(file, json);
    require_valid(&p, json);
    let mut m = setup(&p, sem, io, json);
    let win = window(view, json);
    let mut bps: HashMap<usize, Vec<String>> = HashMap::new();
    for b in breaks {
        for i in p.resolve_locations(b).unwrap_or_else(|e| die(json, 2, &e)) {
            bps.entry(i).or_default().push(b.clone());
        }
    }
    let conds: Vec<Cond> = when
        .iter()
        .map(|w| {
            let mut c = parse_cond(w).unwrap_or_else(|e| die(json, 2, &e));
            p.qualify_cond(&mut c).unwrap_or_else(|e| die(json, 2, &e));
            c
        })
        .collect();
    let markers = !no_markers;
    let stops = stops.max(1);
    let mut snaps = Vec::new();
    let hits = std::cell::Cell::new(0u64);
    let mut end_fault: Option<Fault> = None;
    let record = |m: &Machine, pc: Option<usize>, st: Stop, snaps: &mut Vec<_>| -> bool {
        hits.set(hits.get() + 1);
        if hits.get() >= hit {
            snaps.push(snapshot(&p, m, pc, st.reason, st.detail, None, win));
        }
        snaps.len() >= stops
    };
    let precise = until_step.is_some() || !conds.is_empty();
    let mode;
    if !precise {
        // Fast path: breakpoints become barriers in the optimized program.
        mode = "fast";
        let barriers: HashSet<usize> = bps.keys().copied().collect();
        let ir = compile(&p, wrap(&m), m.cfg.negative, &barriers);
        let mut ex = Exec::new(ir, m.cfg.timeout, false);
        let mut resume = false;
        loop {
            let h = ex.run::<false>(&mut m, &p, markers, resume);
            resume = true;
            match h {
                Halt::Break => {
                    let pc = ex.pc();
                    let detail = pc.and_then(|i| bps.get(&i)).map(|v| v.join(", "));
                    if record(&m, pc, Stop { reason: "breakpoint", detail }, &mut snaps) {
                        break;
                    }
                }
                Halt::Marker => {
                    if record(&m, ex.pc(), Stop { reason: "marker", detail: None }, &mut snaps) {
                        break;
                    }
                }
                Halt::End => {
                    let detail = missed(breaks, &[], hits.get(), hit, snaps.is_empty());
                    snaps.push(snapshot(&p, &m, None, "halt", detail, None, win));
                    break;
                }
                Halt::Fault(f) => {
                    let st = if f.is_limit() { "limit" } else { "error" };
                    snaps.push(snapshot(&p, &m, ex.pc(), st, None, Some(&f), win));
                    end_fault = Some(f);
                    break;
                }
            }
        }
    } else {
        // Precise path: step one command at a time.
        mode = "step";
        let limit = m.cfg.max_steps.unwrap_or(u64::MAX);
        let deadline = m.cfg.timeout.map(|t| std::time::Instant::now() + std::time::Duration::from_secs_f64(t));
        let mut pc = 0usize;
        let mut skip = false;
        let mut cond_prev: Vec<bool> = vec![false; conds.len()];
        let mut step_fired = false;
        let mut n = 0u64;
        loop {
            let mut stop: Option<Stop> = None;
            if !skip {
                if let Some(v) = bps.get(&pc) {
                    stop = Some(Stop { reason: "breakpoint", detail: Some(v.join(", ")) });
                } else if markers && pc < p.ops.len() && p.ops[pc].kind == OpKind::Marker {
                    stop = Some(Stop { reason: "marker", detail: None });
                }
            }
            if stop.is_none() && !step_fired && until_step == Some(m.steps) {
                step_fired = true;
                stop = Some(Stop { reason: "step", detail: Some(format!("step {}", m.steps)) });
            }
            for (k, c) in conds.iter().enumerate() {
                let now = m.eval(c).map(|r| r.0).unwrap_or(false);
                if now && !cond_prev[k] && stop.is_none() {
                    stop = Some(Stop { reason: "condition", detail: Some(c.text.clone()) });
                }
                cond_prev[k] = now;
            }
            if let Some(st) = stop {
                if record(&m, Some(pc).filter(|&x| x < p.ops.len()), st, &mut snaps) {
                    break;
                }
                skip = true;
                continue;
            }
            skip = false;
            if m.steps >= limit {
                let f = Fault::StepLimit { limit };
                snaps.push(snapshot(&p, &m, Some(pc), "limit", None, Some(&f), win));
                end_fault = Some(f);
                break;
            }
            n += 1;
            if n % (1 << 20) == 0 {
                if let Some(d) = deadline {
                    if std::time::Instant::now() >= d {
                        let f = Fault::Timeout { seconds: m.cfg.timeout.unwrap_or(0.0) };
                        snaps.push(snapshot(&p, &m, Some(pc), "limit", None, Some(&f), win));
                        end_fault = Some(f);
                        break;
                    }
                }
            }
            match step::step(&p, &mut m, &mut pc) {
                Ok(step::Ev::Done) => {
                    let mut notes: Vec<String> = until_step.filter(|_| !step_fired).map(|s| format!("program ended before step {s}")).into_iter().collect();
                    notes.extend(missed(breaks, when, hits.get(), hit, snaps.is_empty()));
                    let detail = if notes.is_empty() { None } else { Some(notes.join("; ")) };
                    snaps.push(snapshot(&p, &m, None, "halt", detail, None, win));
                    break;
                }
                Ok(_) => {}
                Err(f) => {
                    let st = if f.is_limit() { "limit" } else { "error" };
                    snaps.push(snapshot(&p, &m, Some(pc), st, None, Some(&f), win));
                    end_fault = Some(f);
                    break;
                }
            }
        }
    }
    let code = match &end_fault {
        Some(f) if f.is_limit() => EXIT_LIMIT,
        Some(_) => EXIT_FAULT,
        None => EXIT_OK,
    };
    if json {
        println!("{}", serde_json::to_string(&json!({"mode": mode, "stops": snaps})).unwrap());
    } else {
        for (i, s) in snaps.iter().enumerate() {
            if i > 0 {
                println!();
            }
            print!("{}", render(s, &p.name));
        }
    }
    code
}

fn cmd_trace(file: &PathBuf, sem: &Sem, io: &Io, from_step: u64, limit: usize, lines: Option<&str>, json: bool) -> i32 {
    let p = load(file, json);
    require_valid(&p, json);
    let mut m = setup(&p, sem, io, json);
    let range = lines.map(|r| {
        let (a, b) = r.split_once(':').unwrap_or((r, r));
        let a: u32 = a.trim().parse().unwrap_or_else(|_| die(json, 2, "bad --lines (use START:END)"));
        let b: u32 = b.trim().parse().unwrap_or_else(|_| die(json, 2, "bad --lines (use START:END)"));
        (a, b)
    });
    let max = m.cfg.max_steps.unwrap_or(u64::MAX);
    let deadline = m.cfg.timeout.map(|t| std::time::Instant::now() + std::time::Duration::from_secs_f64(t));
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let mut pc = 0usize;
    let mut printed = 0usize;
    let mut n = 0u64;
    let (status, fault): (&str, Option<Fault>) = loop {
        if m.steps >= max {
            break ("limit", Some(Fault::StepLimit { limit: max }));
        }
        n += 1;
        if n % (1 << 20) == 0 {
            if let Some(d) = deadline {
                if std::time::Instant::now() >= d {
                    break ("limit", Some(Fault::Timeout { seconds: m.cfg.timeout.unwrap_or(0.0) }));
                }
            }
        }
        let at = pc;
        match step::step(&p, &mut m, &mut pc) {
            Ok(step::Ev::Done) => break ("halt", None),
            Ok(step::Ev::Meta) => {}
            Ok(step::Ev::Ran) => {
                let op = p.ops[at];
                if m.steps <= from_step || range.is_some_and(|(a, b)| op.pos.line < a || op.pos.line > b) {
                    continue;
                }
                if printed >= limit {
                    break ("truncated", None);
                }
                printed += 1;
                if json {
                    let _ = writeln!(
                        out,
                        "{}",
                        json!({"step": m.steps, "line": op.pos.line, "col": op.pos.col, "op": op.kind.label(), "ptr": m.ptr(), "cell": m.cell()})
                    );
                } else {
                    let _ = writeln!(out, "{:>8} {}:{} {} p={} c={}", m.steps, op.pos.line, op.pos.col, op.kind.label(), m.ptr(), m.cell());
                }
            }
            Err(f) => break (if f.is_limit() { "limit" } else { "error" }, Some(f)),
        }
    };
    let at = (pc < p.ops.len()).then(|| json!({"line": p.ops[pc].pos.line, "col": p.ops[pc].pos.col}));
    if json {
        let mut v = json!({"end": status, "steps": m.steps, "printed": printed, "at": at});
        if let Some(f) = &fault {
            v["error"] = snapshot::fault_json(f);
        }
        let _ = writeln!(out, "{v}");
    } else {
        let msg = fault.as_ref().map(|f| format!(": {}", f.message())).unwrap_or_default();
        let _ = writeln!(out, "-- {status} after {} steps, {printed} lines printed{msg}", m.steps);
    }
    match status {
        "error" => EXIT_FAULT,
        "limit" => EXIT_LIMIT,
        _ => EXIT_OK,
    }
}

fn cmd_profile(file: &PathBuf, sem: &Sem, io: &Io, top: usize, json: bool) -> i32 {
    let p = load(file, json);
    require_valid(&p, json);
    let mut m = setup(&p, sem, io, json);
    let ir = fast::compile_with(&p, wrap(&m), m.cfg.negative, &HashSet::new(), false);
    let mut ex = Exec::new(ir, m.cfg.timeout, true);
    let halt = loop {
        match ex.run::<true>(&mut m, &p, false, true) {
            Halt::Marker | Halt::Break => continue,
            h => break h,
        }
    };
    let (status, code) = status_of(&halt);
    let n = p.ops.len();
    let mut at_src = vec![0u64; n];
    let mut entries = vec![0u64; n];
    let mut iters = vec![0u64; n];
    for (k, op) in ex.ir.iter().enumerate() {
        let s = op.src as usize;
        at_src[s] += ex.steps[k];
        match &op.ir {
            fast::Ir::Open(_) => entries[s] += ex.counts[k],
            fast::Ir::Close(o) => iters[ex.ir[*o as usize].src as usize] += ex.counts[k],
            fast::Ir::Mul { .. } | fast::Ir::Scan { .. } => {
                entries[s] += ex.counts[k];
                iters[s] += ex.iters[k];
            }
            _ => {}
        }
    }
    let mut prefix = vec![0u64; n + 1];
    for i in 0..n {
        prefix[i + 1] = prefix[i] + at_src[i];
    }
    let total = m.steps.max(1) as f64;
    let share = |s: u64| (s as f64 / total * 1000.0).round() / 10.0;
    let is_open = |i: usize| p.ops[i].kind == OpKind::Cmd(source::Cmd::Open);
    let inclusive = |i: usize| prefix[p.jump[i] as usize + 1] - prefix[i];
    let mut child_steps = vec![0u64; n];
    for i in 0..n {
        if is_open(i) && p.parent[i] != source::NONE {
            child_steps[p.parent[i] as usize] += inclusive(i);
        }
    }
    let mut loops: Vec<Value> = Vec::new();
    for i in 0..n {
        if is_open(i) && entries[i] > 0 {
            let steps = inclusive(i);
            let own = steps - child_steps[i];
            loops.push(json!({
                "line": p.ops[i].pos.line, "col": p.ops[i].pos.col, "label": profile_label(&p, i),
                "entries": entries[i], "iterations": iters[i], "steps": steps, "self_steps": own,
                "share": share(steps), "self_share": share(own), "depth": p.enclosing(i).len(),
            }));
        }
    }
    loops.sort_by(|a, b| b["self_steps"].as_u64().cmp(&a["self_steps"].as_u64()).then(b["steps"].as_u64().cmp(&a["steps"].as_u64())));
    loops.truncate(top);
    let mut per_line: HashMap<u32, u64> = HashMap::new();
    for i in 0..n {
        *per_line.entry(p.ops[i].pos.line).or_default() += at_src[i];
    }
    let mut lines: Vec<(u32, u64)> = per_line.into_iter().filter(|x| x.1 > 0).collect();
    lines.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    lines.truncate(top);
    let fault = if let Halt::Fault(f) = &halt { Some(snapshot::fault_json(f)) } else { None };
    if json {
        let lines: Vec<Value> = lines
            .iter()
            .map(|(l, s)| json!({"line": l, "steps": s, "share": share(*s), "text": p.lines[(*l - 1) as usize]}))
            .collect();
        let mut v = json!({"status": status, "steps": m.steps, "loops": loops, "lines": lines});
        if let Some(f) = fault {
            v["error"] = f;
        }
        println!("{}", serde_json::to_string(&v).unwrap());
    } else {
        println!("{status}: {} steps", m.steps);
        if let Some(f) = fault {
            println!("error: {}", f["message"].as_str().unwrap_or(""));
        }
        println!("\nhottest loops (self = excluding nested loops; total = including them):");
        println!("{:>14} {:>6} {:>14} {:>6} {:>12} {:>14}  location", "self", "", "total", "", "entries", "iterations");
        for l in &loops {
            let lab = l["label"].as_str().unwrap_or("");
            println!(
                "{:>14} {:>5.1}% {:>14} {:>5.1}% {:>12} {:>14}  {}:{}{}",
                l["self_steps"].as_u64().unwrap_or(0),
                l["self_share"].as_f64().unwrap_or(0.0),
                l["steps"].as_u64().unwrap_or(0),
                l["share"].as_f64().unwrap_or(0.0),
                l["entries"].as_u64().unwrap_or(0),
                l["iterations"].as_u64().unwrap_or(0),
                l["line"],
                l["col"],
                if lab.is_empty() { String::new() } else { format!("  // {lab}") }
            );
        }
        println!("\nhottest lines:");
        for (l, s) in &lines {
            let text = &p.lines[(*l - 1) as usize];
            let short: String = if text.chars().count() > 100 { text.chars().take(97).collect::<String>() + "..." } else { text.clone() };
            println!("{:>14} {:>5.1}%  {:>5} | {}", s, share(*s), l, short);
        }
    }
    code
}

/// A loop's label, or else "in: <label>" of the nearest enclosing loop that has one.
fn profile_label(p: &Program, open: usize) -> String {
    let own = p.loop_label(open);
    if !own.is_empty() {
        return own;
    }
    for o in p.enclosing(open).into_iter().rev() {
        if o == open {
            continue;
        }
        let l = p.loop_label(o);
        if !l.is_empty() {
            return format!("in: {l}");
        }
    }
    String::new()
}

fn cmd_test(paths: &[PathBuf], filter: Option<&str>, json: bool) -> i32 {
    let paths = if paths.is_empty() { vec![PathBuf::from(".")] } else { paths.to_vec() };
    let files = testing::collect(&paths);
    if files.is_empty() {
        die(json, 2, "no *.bftest.toml files found");
    }
    let mut all = Vec::new();
    for f in &files {
        all.extend(testing::run_file(f, filter));
    }
    let failed = all.iter().filter(|r| !r.ok).count();
    if json {
        println!(
            "{}",
            serde_json::to_string(&json!({"passed": all.len() - failed, "failed": failed, "cases": all})).unwrap()
        );
    } else {
        for r in &all {
            println!("{} {} :: {} ({} steps, {} ms)", if r.ok { "ok  " } else { "FAIL" }, r.file, r.name, r.steps, r.ms);
            for f in &r.failures {
                if f.what != "setup" {
                    println!("     {}: expected {} got {}", f.what, f.expected, f.actual);
                }
                if let Some(d) = &f.detail {
                    println!("     {d}");
                }
            }
        }
        println!("\n{} passed, {} failed", all.len() - failed, failed);
    }
    if failed > 0 { EXIT_TEST_FAIL } else { EXIT_OK }
}

fn cmd_strip(file: &PathBuf, keep_lines: bool, keep_markers: bool, json: bool) -> i32 {
    let p = load(file, json);
    require_valid(&p, json);
    let mut s = String::new();
    let mut line = 1;
    for op in &p.ops {
        if keep_lines {
            while line < op.pos.line {
                if !s.is_empty() && !s.ends_with('\n') {
                    s.push('\n');
                }
                line += 1;
            }
        }
        match op.kind {
            OpKind::Cmd(c) => s.push(c.ch()),
            OpKind::Marker if keep_markers => s.push('#'),
            _ => {}
        }
    }
    let settings: Vec<String> = p.pragmas.iter().map(|(k, v, _)| format!("{k}={v}")).collect();
    if json {
        let mut v = json!({"code": s});
        if !settings.is_empty() {
            v["dropped_config"] = json!(settings);
        }
        println!("{v}");
    } else {
        if !settings.is_empty() {
            eprintln!(
                "note: the program's {{config}} is not in the stripped code; run it with the same settings ({})",
                settings.join(" ")
            );
        }
        println!("{s}");
    }
    EXIT_OK
}

fn cmd_suggest(file: &PathBuf, line: Option<u32>, timeout: f64, opt: prove::Options, sem: &Sem, json: bool) -> i32 {
    let src = std::fs::read_to_string(file).unwrap_or_else(|e| die(json, 2, &format!("cannot read {}: {e}", file.display())));
    let p = Program::parse(&file.display().to_string(), &src);
    require_valid(&p, json);
    let m = setup(&p, sem, &Io::default(), json);
    let res = prove::suggest::suggest(&p, &src, &m.cfg, &opt, line, timeout);
    let found = res.iter().filter(|s| s.status == "found").count();
    let missed = res.iter().filter(|s| s.status != "found").count();
    if json {
        println!("{}", json!({"status": if missed == 0 { "ok" } else { "incomplete" }, "found": found, "not_found": missed, "file": p.name, "loops": res}));
    } else {
        if res.is_empty() {
            println!("{}: nothing to suggest{}: every loop inside a contract has an invariant, or the contract proves without one", p.name, if line.is_some() { " on that line" } else { "" });
        }
        for s in &res {
            let time = if s.millis >= 1000 { format!("{:.1}s", s.millis as f64 / 1000.0) } else { format!("{}ms", s.millis) };
            println!("{}:{}:{} loop in the contract at line {}", p.name, s.line, s.col, s.contract_line);
            match &s.invariant {
                Some(inv) => {
                    println!("  {inv}");
                    println!("  {} ({time})", s.message);
                }
                None => println!("  {}: {} ({time})", s.status, s.message),
            }
        }
    }
    if missed == 0 { 0 } else { EXIT_UNPROVED }
}

fn cmd_prove(files: &[PathBuf], method: &str, line: Option<u32>, mut opt: prove::Options, sem: &Sem, json: bool) -> i32 {
    if files.is_empty() {
        die(json, 2, "give one or more .bf files to prove");
    }
    opt.method = match method {
        "auto" => prove::Method::Auto,
        "exhaustive" => prove::Method::Exhaustive,
        "smt" => prove::Method::Smt,
        m => die(json, 2, &format!("--method must be auto, exhaustive or smt (got {m})")),
    };
    let mut all: Vec<(String, prove::Outcome)> = Vec::new();
    for file in files {
        let p = load(file, json);
        require_valid(&p, json);
        let m = setup(&p, sem, &Io::default(), json);
        let res = prove::prove(&p, &m.cfg, &opt, line);
        if !json {
            if res.is_empty() {
                println!("{}: no {{requires ...}} ... {{ensures ...}} contracts{}", p.name, if line.is_some() { " on that line" } else { "" });
            }
            for o in &res {
                let head = match o.status {
                    "proved" => "proved",
                    "failed" => "FAILED",
                    _ => "not proved",
                };
                println!("{}:{}:{} {{{}}}", p.name, o.line, o.col, o.contract);
                let time = if o.millis >= 1000 { format!("{:.1}s", o.millis as f64 / 1000.0) } else { format!("{}ms", o.millis) };
                println!("  {head}: {} ({time})", o.message);
                if let Some(at) = o.at {
                    let src = p.lines.get((at.line - 1) as usize).map(|l| l.trim()).unwrap_or("");
                    println!("  at {}:{}: {src}", at.line, at.col);
                }
                if !o.state.is_empty() {
                    let s: Vec<String> = o.state.iter().map(|v| format!("{}={}", v.name, v.value)).collect();
                    println!("  cells at that point: {}", s.join(" "));
                }
            }
        }
        all.extend(res.into_iter().map(|o| (p.name.clone(), o)));
    }
    let count = |s: &str| all.iter().filter(|(_, o)| o.status == s).count();
    let (proved, failed, unknown) = (count("proved"), count("failed"), count("unknown"));
    let code = if failed > 0 {
        EXIT_TEST_FAIL
    } else if unknown > 0 || all.is_empty() {
        EXIT_UNPROVED
    } else {
        EXIT_OK
    };
    if json {
        let list: Vec<Value> = all
            .iter()
            .map(|(f, o)| {
                let mut v = serde_json::to_value(o).unwrap();
                v["file"] = json!(f);
                v
            })
            .collect();
        println!(
            "{}",
            json!({"status": if code == EXIT_OK { "proved" } else if failed > 0 { "failed" } else { "unproved" },
                   "proved": proved, "failed": failed, "unknown": unknown, "contracts": list})
        );
    } else if !all.is_empty() {
        println!("{} contract(s): {proved} proved, {failed} failed, {unknown} not proved", all.len());
    }
    code
}

const GUIDE: &str = include_str!("guide.md");

/// The guide's sections: (topic, text). The topic is the heading's first word, lowercased.
fn guide_sections() -> Vec<(String, &'static str)> {
    let mut out = Vec::new();
    let mut start: Option<(String, usize)> = None;
    let mut pos = 0;
    for line in GUIDE.split_inclusive('\n') {
        if let Some(h) = line.strip_prefix("## ") {
            if let Some((t, s)) = start.take() {
                out.push((t, GUIDE[s..pos].trim_end()));
            }
            start = Some((h.split_whitespace().next().unwrap_or("").to_lowercase(), pos));
        }
        pos += line.len();
    }
    if let Some((t, s)) = start {
        out.push((t, GUIDE[s..].trim_end()));
    }
    out
}

fn cmd_guide(topic: Option<&str>, j: bool) -> i32 {
    let text = match topic {
        None => GUIDE.trim_end(),
        Some(t) => {
            let sections = guide_sections();
            match sections.iter().find(|(name, _)| name.eq_ignore_ascii_case(t)) {
                Some((_, text)) => *text,
                None => {
                    let names: Vec<&str> = sections.iter().map(|(n, _)| n.as_str()).collect();
                    die(j, 2, &format!("no guide topic `{t}`; topics: {}", names.join(", ")))
                }
            }
        }
    };
    if j {
        println!("{}", json!({"status": "ok", "topic": topic, "text": text}));
    } else {
        println!("{text}");
    }
    0
}

fn main() {
    // Exit quietly when stdout is closed early (e.g. `bfdev annotate x.bf | head`).
    #[cfg(unix)]
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_DFL);
    }
    let cli = Cli::parse();
    let j = cli.json;
    let code = match &cli.cmd {
        Command::Check { file, allow, loops } => cmd_check(file, allow, *loops, j),
        Command::Annotate { file, rle } => cmd_annotate(file, *rle, j),
        Command::Run { file, sem, io, view, dump_markers } => cmd_run(file, sem, io, view, *dump_markers, j),
        Command::Debug { file, sem, io, view, breaks, hit, until_step, when, stops, no_markers } => {
            cmd_debug(file, sem, io, view, breaks, *hit, *until_step, when, *stops, *no_markers, j)
        }
        Command::Trace { file, sem, io, from_step, limit, lines } => cmd_trace(file, sem, io, *from_step, *limit, lines.as_deref(), j),
        Command::Profile { file, sem, io, top } => cmd_profile(file, sem, io, *top, j),
        Command::Test { paths, filter } => cmd_test(paths, filter.as_deref(), j),
        Command::Prove { files, method, line, max_cases, max_steps, timeout, solver, smt_timeout, emit_smt, no_cache, cells, overflow } => {
            let sem = Sem { cells: *cells, overflow: overflow.clone(), ..Sem::default() };
            let opt = prove::Options {
                method: prove::Method::Auto,
                max_cases: *max_cases,
                max_steps: *max_steps,
                solver: solver.clone().or_else(|| std::env::var("BFDEV_SOLVER").ok()).unwrap_or_else(|| format!("z3 -in -t:{}", (*smt_timeout * 1000.0).max(1.0) as u64)),
                emit: emit_smt.clone(),
                timeout: *timeout,
                quick: None,
                cache: !*no_cache,
            };
            cmd_prove(files, method, *line, opt, &sem, j)
        }
        Command::Suggest { file, line, timeout, solver, smt_timeout, cells, overflow } => {
            let sem = Sem { cells: *cells, overflow: overflow.clone(), ..Sem::default() };
            let opt = prove::Options {
                method: prove::Method::Smt,
                max_cases: 1 << 20,
                max_steps: 1_000_000,
                solver: solver.clone().or_else(|| std::env::var("BFDEV_SOLVER").ok()).unwrap_or_else(|| format!("z3 -in -t:{}", (*smt_timeout * 1000.0).max(1.0) as u64)),
                emit: None,
                timeout: 10.0,
                quick: None,
                cache: false,
            };
            cmd_suggest(file, *line, *timeout, opt, &sem, j)
        }
        Command::Guide { topic } => cmd_guide(topic.as_deref(), j),
        Command::Strip { file, keep_lines, keep_markers } => cmd_strip(file, *keep_lines, *keep_markers, j),
    };
    exit(code)
}
