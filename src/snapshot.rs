//! Machine-readable (and human-readable) views of the machine state.

use crate::machine::{Fault, Machine};
use crate::source::Program;
use serde::Serialize;
use serde_json::Value;

#[derive(Clone, Copy, Debug)]
pub enum Window {
    Around(i64),
    Range(i64, i64),
}

impl Window {
    pub fn parse(around: Option<i64>, range: Option<&str>) -> Result<Window, String> {
        if let Some(r) = range {
            let (a, b) = r.split_once(':').ok_or("window must be START:END")?;
            let a: i64 = a.trim().parse().map_err(|_| "bad window start")?;
            let b: i64 = b.trim().parse().map_err(|_| "bad window end")?;
            if a > b || b - a > 100_000 {
                return Err("window must be START:END with at most 100000 cells".into());
            }
            return Ok(Window::Range(a, b));
        }
        Ok(Window::Around(around.unwrap_or(8).clamp(0, 50_000)))
    }
}

#[derive(Serialize)]
pub struct At {
    pub line: u32,
    pub col: u32,
    pub op: String,
    pub source: String,
}

#[derive(Serialize)]
pub struct LoopFrame {
    pub line: u32,
    pub col: u32,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub label: String,
}

#[derive(Serialize)]
pub struct TapeView {
    pub start: i64,
    pub cells: Vec<u32>,
    pub nonzero_extent: Option<[i64; 2]>,
}

#[derive(Serialize)]
pub struct OutView {
    pub len: usize,
    /// Last bytes of the output (lossy UTF-8).
    pub tail: String,
    pub truncated: bool,
}

#[derive(Serialize)]
pub struct Snapshot {
    pub reason: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    pub steps: u64,
    /// The op that would run next (None when the program ended).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub at: Option<At>,
    /// Loops containing `at`, outermost first.
    pub loops: Vec<LoopFrame>,
    pub ptr: i64,
    pub cell: u32,
    pub tape: TapeView,
    pub output: OutView,
    pub input_consumed: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<Value>,
}

pub const OUTPUT_TAIL: usize = 512;

pub fn fault_json(f: &Fault) -> Value {
    let mut v = serde_json::to_value(f).unwrap();
    v["message"] = Value::String(f.message());
    v
}

pub fn snapshot(p: &Program, m: &Machine, pc: Option<usize>, reason: &str, detail: Option<String>, fault: Option<&Fault>, win: Window) -> Snapshot {
    let at = pc.filter(|&i| i < p.ops.len()).map(|i| {
        let op = p.ops[i];
        At {
            line: op.pos.line,
            col: op.pos.col,
            op: op.kind.label(),
            source: p.lines.get((op.pos.line - 1) as usize).cloned().unwrap_or_default(),
        }
    });
    let loops = pc
        .map(|i| {
            p.enclosing(i)
                .into_iter()
                .map(|o| LoopFrame { line: p.ops[o].pos.line, col: p.ops[o].pos.col, label: p.loop_label(o) })
                .collect()
        })
        .unwrap_or_default();
    let ptr = m.ptr();
    let (a, b) = match win {
        Window::Around(r) => {
            let lowest = -(m.org as i64);
            ((ptr - r).max(lowest), ptr + r)
        }
        Window::Range(a, b) => (a, b),
    };
    let cells = (a..=b).map(|i| m.at(i)).collect();
    let out = &m.out;
    let tail_start = out.len().saturating_sub(OUTPUT_TAIL);
    Snapshot {
        reason: reason.to_string(),
        detail,
        steps: m.steps,
        at,
        loops,
        ptr,
        cell: m.cell(),
        tape: TapeView { start: a, cells, nonzero_extent: m.nonzero_extent().map(|(x, y)| [x, y]) },
        output: OutView { len: out.len(), tail: String::from_utf8_lossy(&out[tail_start..]).into_owned(), truncated: tail_start > 0 },
        input_consumed: m.inpos,
        error: fault.map(fault_json),
    }
}

pub fn render(s: &Snapshot, file: &str) -> String {
    let mut o = String::new();
    let place = match &s.at {
        Some(a) => format!("{file}:{}:{}", a.line, a.col),
        None => "end of program".into(),
    };
    o += &format!("== {} at {} (step {})", s.reason, place, s.steps);
    if let Some(d) = &s.detail {
        o += &format!(" [{d}]");
    }
    o += "\n";
    if let Some(e) = &s.error {
        o += &format!("error: {}\n", e["message"].as_str().unwrap_or(""));
    }
    if let Some(a) = &s.at {
        let gutter = format!("{:>5} | ", a.line);
        o += &format!("{gutter}{}\n", a.source);
        let pad: String = a.source.chars().take((a.col - 1) as usize).map(|c| if c == '\t' { '\t' } else { ' ' }).collect();
        o += &format!("{:>5} | {pad}^ next: {}\n", "", a.op);
    }
    for (i, l) in s.loops.iter().enumerate() {
        let lab = if l.label.is_empty() { String::new() } else { format!("  // {}", l.label) };
        o += &format!("{}in loop [ at {}:{}{}\n", "  ".repeat(i), l.line, l.col, lab);
    }
    o += &format!("ptr={} cell={}\n", s.ptr, s.cell);
    let mut cells = Vec::new();
    for (i, v) in s.tape.cells.iter().enumerate() {
        let idx = s.tape.start + i as i64;
        if idx == s.ptr {
            cells.push(format!("[@{idx}={v}]"));
        } else {
            cells.push(format!("@{idx}={v}"));
        }
    }
    o += &format!("tape: {}\n", cells.join(" "));
    if let Some([a, b]) = s.tape.nonzero_extent {
        o += &format!("non-zero cells span @{a}..@{b}\n");
    }
    o += &format!(
        "output: {} bytes{}: {:?}\n",
        s.output.len,
        if s.output.truncated { " (tail)" } else { "" },
        s.output.tail
    );
    o
}
