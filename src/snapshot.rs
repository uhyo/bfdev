//! Machine-readable (and human-readable) views of the machine state.

use crate::machine::{Fault, Machine};
use crate::source::Program;
use serde::Serialize;
use serde_json::Value;
use std::sync::atomic::{AtomicBool, Ordering};

/// `--all-names`: list every layout name in text dumps, not only those of the current frame.
pub static ALL_NAMES: AtomicBool = AtomicBool::new(false);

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
pub struct NamedCell {
    pub name: String,
    pub cell: i64,
    pub value: u32,
    /// The mark the name is relative to (none for names at fixed cells).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mark: Option<String>,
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
    pub input_len: usize,
    /// The byte the last `,` read; -1 before any read and at the end of the input.
    pub last_read: i64,
    /// The mark set most recently.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub last_mark: Option<String>,
    /// Positions recorded by `{mark NAME}`.
    #[serde(skip_serializing_if = "serde_json::Map::is_empty")]
    pub marks: serde_json::Map<String, Value>,
    /// `{layout}` names that can be resolved right now.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub names: Vec<NamedCell>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<Value>,
    #[serde(skip)]
    pub max: u32,
}

pub const OUTPUT_TAIL: usize = 512;

/// Output bytes as text: as-is when they are valid UTF-8, otherwise with
/// escapes for bytes that are not printable ASCII (\n, \xff, ...).
pub fn escape_bytes(b: &[u8]) -> String {
    match std::str::from_utf8(b) {
        Ok(s) => s.to_string(),
        Err(_) => b.escape_ascii().to_string(),
    }
}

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
    let mut tail_start = out.len().saturating_sub(OUTPUT_TAIL);
    while tail_start > 0 && tail_start < out.len() && (out[tail_start] & 0xC0) == 0x80 && out.len() - tail_start < OUTPUT_TAIL + 3 {
        tail_start -= 1;
    }
    Snapshot {
        reason: reason.to_string(),
        detail,
        steps: m.steps,
        at,
        loops,
        ptr,
        cell: m.cell(),
        tape: TapeView { start: a, cells, nonzero_extent: m.nonzero_extent().map(|(x, y)| [x, y]) },
        output: OutView { len: out.len(), tail: escape_bytes(&out[tail_start..]), truncated: tail_start > 0 },
        input_consumed: m.inpos,
        input_len: m.input.len(),
        last_read: m.last_in,
        last_mark: m.last_mark_name(),
        marks: marks_json(m),
        names: names_of(p, m),
        error: fault.map(fault_json),
        max: m.max,
    }
}

fn marks_json(m: &Machine) -> serde_json::Map<String, Value> {
    let mut v: Vec<_> = m.marks.iter().collect::<Vec<_>>();
    v.sort();
    v.into_iter().map(|(k, x)| (k.clone(), Value::from(*x))).collect()
}

fn names_of(p: &Program, m: &Machine) -> Vec<NamedCell> {
    p.layout
        .iter()
        .filter_map(|(n, a)| m.resolve(a).ok().map(|c| NamedCell { name: n.clone(), cell: c, value: m.at(c), mark: root_mark(m, a) }))
        .collect()
}

/// The mark a layout address hangs off, following layout names that refer to other names.
fn root_mark(m: &Machine, a: &crate::source::Addr) -> Option<String> {
    let mut a = a.clone();
    for _ in 0..10 {
        match &a.base {
            crate::source::Base::Name(n) => {
                if m.marks.contains_key(n) {
                    return Some(n.clone());
                }
                a = m.names.get(n)?.clone();
            }
            _ => return None,
        }
    }
    None
}

/// `248` -> `248(-8)` for values in the upper half of the cell range.
fn val(v: u32, max: u32) -> String {
    if max >= 255 && v > max / 2 {
        format!("{v}({})", v as i64 - max as i64 - 1)
    } else {
        v.to_string()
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
        // Show at most about 100 characters of a long line, around the column.
        let chars: Vec<char> = a.source.chars().collect();
        let col = (a.col - 1) as usize;
        let (from, to) = if chars.len() > 110 {
            let from = col.saturating_sub(50);
            (from, (from + 100).min(chars.len()))
        } else {
            (0, chars.len())
        };
        let mut shown: String = chars[from..to].iter().collect();
        if from > 0 {
            shown = format!("...{shown}");
        }
        if to < chars.len() {
            shown.push_str("...");
        }
        o += &format!("{gutter}{shown}\n");
        let lead = if from > 0 { 3 } else { 0 };
        let pad: String = " ".repeat(lead)
            + &chars[from..col.min(chars.len()).max(from)].iter().map(|c| if *c == '\t' { '\t' } else { ' ' }).collect::<String>();
        o += &format!("{:>5} | {pad}^ next: {}\n", "", a.op);
    }
    for (i, l) in s.loops.iter().enumerate() {
        let lab = if l.label.is_empty() { String::new() } else { format!("  // {}", l.label) };
        o += &format!("{}in loop [ at {}:{}{}\n", "  ".repeat(i), l.line, l.col, lab);
    }
    o += &format!("ptr={} cell={}\n", s.ptr, val(s.cell, s.max));
    if !s.marks.is_empty() {
        let ms: Vec<String> = s.marks.iter().map(|(k, v)| format!("{k}={v}")).collect();
        o += &format!("marks: {}\n", ms.join(" "));
    }
    if !s.names.is_empty() {
        // Names of other frames are usually noise: show fixed names and those of the latest mark.
        let all = ALL_NAMES.load(Ordering::Relaxed);
        let shown: Vec<&NamedCell> =
            s.names.iter().filter(|n| all || n.mark.is_none() || n.mark == s.last_mark).collect();
        let ns: Vec<String> = shown.iter().map(|n| format!("{}(@{})={}", n.name, n.cell, val(n.value, s.max))).collect();
        let hidden = s.names.len() - shown.len();
        let more = if hidden > 0 { format!(" (+{hidden} of other marks: --all-names)") } else { String::new() };
        let frame = match &s.last_mark {
            Some(mk) if !all && shown.iter().any(|n| n.mark.as_deref() == Some(mk)) => format!(" [frame {mk}]"),
            _ => String::new(),
        };
        o += &format!("names{frame}: {}{more}\n", ns.join(" "));
    }
    let mut cells = Vec::new();
    for (i, v) in s.tape.cells.iter().enumerate() {
        let idx = s.tape.start + i as i64;
        let v = val(*v, s.max);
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
    if s.input_len > 0 || s.input_consumed > 0 {
        let last = match s.last_read {
            -1 if s.input_consumed > 0 => ", last read hit the end".to_string(),
            -1 => String::new(),
            b => format!(", last byte read \"{}\"", escape_bytes(&[b as u8])),
        };
        o += &format!("input: {} of {} bytes read{last}\n", s.input_consumed, s.input_len);
    }
    o += &format!(
        "output: {} bytes{}: \"{}\"\n",
        s.output.len,
        if s.output.truncated { " (tail)" } else { "" },
        s.output.tail
    );
    o
}
