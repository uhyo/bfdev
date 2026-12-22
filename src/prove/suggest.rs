//! Suggest loop invariants: guess candidate conditions, keep the ones that hold on
//! sampled runs, then let the solver drop the ones it cannot carry from one pass to
//! the next (Houdini). What is left, if the contract then proves, is shrunk to the
//! conditions the proof needs and printed. Nothing is written into the file.
//!
//! Candidates come from two places:
//! - relations learned from the cells at the loop head in sampled runs: constants,
//!   sums and differences of up to three values (exactly, or mod 256 / 65536, with
//!   `xl+256*xh` pairs), min and max of cells and amounts consumed so far, and 0/1
//!   cells that equal a comparison;
//! - templates: `c=0`, `c=old(c)`, `c<=1`, transfers `a+b=old(a)`, saturating
//!   `a=(old(a)-b)*(old(a)>b)`, and each `ensures` condition with `old(k)` replaced
//!   by what is consumed of k so far.
//!
//! Only loops that end where they started are handled.

use super::{domains, smt_any, Options, Outcome, Setup};
use crate::machine::{Config, Machine};
use crate::source::{AnnKind, Cmd, OpKind, Program};
use serde::Serialize;
use std::collections::HashSet;
use std::time::Instant;

#[derive(Serialize, Debug)]
pub struct Suggestion {
    /// The loop's `[`.
    pub line: u32,
    pub col: u32,
    /// The `{requires}` of the contract it is in.
    pub contract_line: u32,
    /// found, not found, or skipped.
    pub status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub invariant: Option<String>,
    pub message: String,
    pub millis: u64,
}

/// Small deterministic random numbers (xorshift), so that runs repeat.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }
}

const SAMPLES: usize = 80;
const MAX_ROWS: usize = 3000;

pub fn suggest(p: &Program, src: &str, cfg: &Config, opt: &Options, only_line: Option<u32>, timeout: f64) -> Vec<Suggestion> {
    let mut out = Vec::new();
    for ci in 0..p.contracts.len() {
        let req_line = p.annots[p.contracts[ci].requires as usize].pos.line;
        let loops = loops_of(p, ci);
        let has_inv = |q: &Program, o: usize| matches!(q.ops.get(o + 1).map(|x| x.kind), Some(OpKind::Assert(a)) if q.annots[a as usize].kind == AnnKind::Invariant);
        // --line: the contract's requires line (its loops without an invariant), or
        // a loop's own line (that loop, replacing its invariant).
        let named_loop = |o: usize| only_line == Some(p.ops[o].pos.line);
        let wanted: Vec<usize> = (0..loops.len())
            .filter(|&k| {
                let o = loops[k];
                match only_line {
                    Some(l) => named_loop(o) || (req_line == l && !has_inv(p, o)),
                    None => !has_inv(p, o),
                }
            })
            .collect();
        if wanted.is_empty() {
            continue;
        }
        // Work on a copy of the source that gains each invariant found, so that the
        // next loop is tried with the ones before it in place.
        let mut cur = src.to_string();
        for &k in &wanted {
            let t0 = Instant::now();
            let q = Program::parse(&p.name, &cur);
            let o = loops_of(&q, ci)[k];
            let pos = p.ops[loops[k]].pos;
            let mut sg = Suggestion { line: pos.line, col: pos.col, contract_line: req_line, status: "skipped", invariant: None, message: String::new(), millis: 0 };
            let s = match Setup::new(&q, &q.contracts[ci], cfg) {
                Ok(s) => s,
                Err((m, _)) => {
                    sg.message = format!("the contract cannot be proved as written: {m}");
                    out.push(sg);
                    continue;
                }
            };
            if !named_loop(loops[k]) {
                // Proved already (with what was found so far)? Then this loop needs nothing.
                let mut first = outcome(&q, ci);
                smt_any(&s, &smt_opt(opt), &mut first);
                if first.status == "proved" {
                    // Nothing to suggest: the contract proves as it is (or with the
                    // invariants found before this loop).
                    let _ = t0;
                    break;
                }
            }
            let (r, next) = one_loop(&q, &cur, ci, o, &s, cfg, opt, timeout);
            sg = Suggestion { line: pos.line, col: pos.col, millis: t0.elapsed().as_millis() as u64, ..r };
            if let Some(n) = next {
                cur = n;
            }
            out.push(sg);
        }
    }
    out
}

/// The loops of contract ci, not counting those in contracts inside it.
fn loops_of(p: &Program, ci: usize) -> Vec<usize> {
    let c = &p.contracts[ci];
    let mut loops = Vec::new();
    let mut i = c.start + 1;
    while i < c.end {
        if let OpKind::Assert(a) = p.ops[i].kind {
            if let Some(inner) = p.contracts.iter().find(|x| x.requires == a) {
                i = inner.end + 1;
                continue;
            }
        }
        if let OpKind::Cmd(Cmd::Open) = p.ops[i].kind {
            loops.push(i);
        }
        i += 1;
    }
    loops
}

fn outcome(p: &Program, ci: usize) -> Outcome {
    let req = &p.annots[p.contracts[ci].requires as usize];
    Outcome {
        line: req.pos.line,
        col: req.pos.col,
        contract: req.text.clone(),
        status: "unknown",
        method: "none",
        cases: None,
        failing_cases: None,
        conditions: None,
        message: String::new(),
        at: None,
        inputs: Vec::new(),
        state: Vec::new(),
        uses: Vec::new(),
        millis: 0,
        cached: false,
    }
}

fn smt_opt(opt: &Options) -> Options {
    Options { quick: None, cache: false, ..opt.clone() }
}

/// One sampled state at the loop head.
struct Row {
    ptr: i64,
    now: Vec<i64>,
    old: Vec<i64>,
}

#[allow(clippy::too_many_arguments)]
fn one_loop(p: &Program, src: &str, ci: usize, open: usize, s: &Setup, cfg: &Config, opt: &Options, timeout: f64) -> (Suggestion, Option<String>) {
    let c = &p.contracts[ci];
    let req = &p.annots[c.requires as usize];
    let pos = p.ops[open].pos;
    let mut sg = Suggestion { line: pos.line, col: pos.col, contract_line: req.pos.line, status: "not found", invariant: None, message: String::new(), millis: 0 };
    let close = p.jump[open] as usize;
    // An invariant already there is replaced; its `decreases` is kept.
    let old_inv = match p.ops.get(open + 1).map(|x| x.kind) {
        Some(OpKind::Assert(a)) if p.annots[a as usize].kind == AnnKind::Invariant => Some(a as usize),
        _ => None,
    };
    let mut decreases = old_inv.and_then(|a| {
        let t = &p.annots[a].text;
        t.find("decreases").map(|k| t[k..].trim().to_string())
    });
    let deadline = Instant::now() + std::time::Duration::from_secs_f64(timeout);

    // 1. Sample runs: the cells around the contract each time the loop condition
    // is tested.
    let offs: Vec<i64> = s.frame.keys().copied().collect();
    let win = Window::new(&offs);
    let samples = sample_inputs(s, &offs, &win, &p.annots[c.requires as usize].text);
    let wrows = record(p, s, &win, &samples, open, close);
    if wrows.is_empty() {
        sg.message = "no sampled input reached the loop".into();
        return (sg, None);
    }
    let rows: Vec<Row> = wrows.iter().map(|r| Row { ptr: r.ptr, now: offs.iter().map(|&o| r.now[win.ix(o)]).collect(), old: offs.iter().map(|&o| r.old[win.ix(o)]).collect() }).collect();
    let label = |o: i64| -> String {
        let l = s.frame[&o].clone();
        // `@F+3` reads as @F plus 3 inside a sum: write `@(F+3)`.
        if l.starts_with('@') && l[1..].contains(['+', '-']) { format!("@({})", &l[1..]) } else { l }
    };
    let mut learned = learn(s, &offs, &rows, &label);
    let moving = wrows.iter().any(|r| r.ptr != wrows[0].ptr) || !s.spans.is_empty();
    if moving {
        let (facts, dec) = learn_moving(s, &offs, &win, &wrows, &label);
        learned.extend(facts);
        if decreases.is_none() {
            decreases = dec;
        }
    }
    let templates = templates(p, c.ensures as usize, s, &offs, &label);
    let valid = |x: &String| crate::source::parse_cond(x).is_ok();
    let learned: Vec<String> = dedup(learned.into_iter().filter(valid).collect());
    let mut all = learned.clone();
    for t in templates.into_iter().filter(valid) {
        if !all.contains(&t) {
            all.push(t);
        }
    }

    // 2. Keep what holds on the samples, then what the solver can carry (Houdini).
    let mut last = String::new();
    let mut found: Option<Vec<String>> = None;
    for cands in [learned, all] {
        if cands.is_empty() || Instant::now() > deadline {
            continue;
        }
        match houdini(p, src, ci, open, old_inv, decreases.as_deref(), cands, &samples, &win, cfg, opt, deadline) {
            Ok(cs) => {
                found = Some(cs);
                break;
            }
            Err(m) => last = m,
        }
    }
    let Some(mut cs) = found else {
        sg.message = if Instant::now() > deadline {
            format!("stopped at the {timeout}s limit; last: {last}")
        } else {
            format!("no invariant found from the candidates; the last attempt: {last}")
        };
        return (sg, None);
    };
    // 3. Shrink: drop the conditions the proof does not need, first in large chunks
    // (most candidates are true but useless), then one at a time.
    let mut chunk = cs.len().div_ceil(2).max(1);
    loop {
        let mut k = 0;
        while k < cs.len() && Instant::now() < deadline {
            let trial: Vec<String> = cs.iter().enumerate().filter(|(i, _)| *i < k || *i >= k + chunk).map(|(_, y)| y.clone()).collect();
            match check(p, src, ci, open, old_inv, decreases.as_deref(), &trial, cfg, opt) {
                Some(o) if o.status == "proved" => cs = trial,
                _ => k += chunk,
            }
        }
        if chunk == 1 || Instant::now() >= deadline {
            break;
        }
        chunk = chunk.div_ceil(2);
    }
    let mut text = cs.join(" ");
    if let Some(d) = &decreases {
        text = if text.is_empty() { d.clone() } else { format!("{text} {d}") };
    }
    sg.status = "found";
    sg.invariant = Some(format!("{{invariant {text}}}"));
    sg.message = format!("the contract proves with it ({} sampled inputs)", samples.len());
    let next = with_invariant(p, src, open, old_inv, decreases.as_deref(), &cs);
    (sg, Some(next))
}

fn dedup(v: Vec<String>) -> Vec<String> {
    let mut seen = HashSet::new();
    v.into_iter().filter(|x| seen.insert(x.clone())).collect()
}

/// The cells sampled around a contract: its frame, and room on both sides for
/// strings and moving loops (offsets from the contract's start).
struct Window {
    lo: i64,
    hi: i64,
}
impl Window {
    fn new(offs: &[i64]) -> Window {
        let lo = offs.first().copied().unwrap_or(0).min(0) - 8;
        let hi = offs.last().copied().unwrap_or(0).max(0) + 24;
        Window { lo, hi }
    }
    fn len(&self) -> usize {
        (self.hi - self.lo + 1) as usize
    }
    fn ix(&self, off: i64) -> usize {
        (off - self.lo) as usize
    }
}

/// Inputs that satisfy the requires: random values in each cell's range, with the
/// ends of the range often. For a contract over a string (a range up to next0),
/// a string of random length is written from the start, with characters drawn
/// near the numbers in the requires.
fn sample_inputs(s: &Setup, offs: &[i64], win: &Window, req_text: &str) -> Vec<Vec<i64>> {
    let (doms, _) = domains(s);
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut out: Vec<Vec<i64>> = Vec::new();
    let mut m = machine(s);
    let base = s.abs.unwrap_or(0);
    // Characters for strings: near the numbers the requires mentions.
    let mut nums: Vec<i64> = req_text
        .split(|ch: char| !ch.is_ascii_digit())
        .filter_map(|t| t.parse::<i64>().ok())
        .filter(|&n| n > 0 && n <= s.cfg.mask() as i64)
        .collect();
    nums.sort();
    nums.dedup();
    let strings = !s.spans.is_empty() || !s.mod_spans.is_empty();
    for _ in 0..SAMPLES * 60 {
        if out.len() >= SAMPLES {
            break;
        }
        let mut v = vec![0i64; win.len()];
        if strings {
            let len = rng.range(0, 10);
            for k in 0..len {
                let ch = if nums.len() >= 2 && rng.next() % 4 != 0 {
                    let i = rng.range(0, nums.len() as i64 - 2) as usize;
                    rng.range(nums[i], nums[i + 1])
                } else if !nums.is_empty() && rng.next() % 2 == 0 {
                    nums[rng.range(0, nums.len() as i64 - 1) as usize]
                } else {
                    rng.range(1, s.cfg.mask() as i64)
                };
                v[win.ix(k)] = ch;
            }
        }
        for (k, &(lo, hi)) in doms.iter().enumerate() {
            let o = offs[k];
            if strings && !s.pinned.contains_key(&o) && !s.bounds.contains_key(&o) {
                continue;
            }
            v[win.ix(o)] = match rng.next() % 8 {
                0 => lo,
                1 => hi,
                2 => (lo + 1).min(hi),
                3 => rng.range(lo, lo.saturating_add(15).min(hi)),
                _ => rng.range(lo, hi),
            };
        }
        if out.contains(&v) {
            continue;
        }
        fresh(&mut m, s, win, &v, base);
        if m.apply_annotation(s.req).is_ok() {
            out.push(v);
        }
    }
    out
}

fn machine(s: &Setup) -> Machine {
    let mut cfg = s.cfg.clone();
    if s.abs.is_none() {
        cfg.negative = true;
    }
    cfg.timeout = None;
    cfg.max_steps = None;
    let mut m = Machine::new(cfg, Vec::new());
    m.names = s.names.clone();
    m
}

fn fresh(m: &mut Machine, s: &Setup, win: &Window, v: &[i64], base: i64) {
    for i in (base + win.lo - 16)..=(base + win.hi + 16) {
        let _ = m.poke(i, 0);
    }
    for (k, &x) in v.iter().enumerate() {
        let _ = m.poke(base + win.lo + k as i64, x as u32);
    }
    m.place(base);
    m.marks.unset_all();
    for (n, off) in &s.preset {
        m.marks.insert(n.clone(), base + off);
    }
    m.last_mark = None;
    m.frames.clear();
    m.steps = 0;
    m.out.clear();
    m.watch = None;
}

/// One sampled state at the loop head, over the whole window.
struct WRow {
    sample: usize,
    ptr: i64,
    now: Vec<i64>,
    old: Vec<i64>,
}

fn record(p: &Program, s: &Setup, win: &Window, samples: &[Vec<i64>], open: usize, close: usize) -> Vec<WRow> {
    let mut m = machine(s);
    let base = s.abs.unwrap_or(0);
    let mut rows = Vec::new();
    for (si, v) in samples.iter().enumerate() {
        fresh(&mut m, s, win, v, base);
        if m.apply_annotation(s.req).is_err() {
            continue;
        }
        let mut seen = Vec::new();
        let mut pc = s.c.start + 1;
        let mut ok = true;
        while pc < s.c.end {
            if pc == open || pc == close {
                let now = (win.lo..=win.hi).map(|o| m.at(base + o) as i64).collect();
                seen.push(WRow { sample: si, ptr: m.ptr() - base, now, old: v.clone() });
            }
            if crate::step::step(p, &mut m, &mut pc).is_err() || m.steps > 2_000_000 {
                ok = false;
                break;
            }
        }
        if ok {
            rows.extend(seen);
        }
    }
    // Keep it quick: an even spread of the rows.
    if rows.len() > MAX_ROWS {
        let k = rows.len() / MAX_ROWS + 1;
        rows = rows.into_iter().enumerate().filter(|(i, _)| i % k == 0).map(|(_, r)| r).collect();
    }
    rows
}

/// Run one sample with the program as it is; the fault, if any.
fn run_one(p: &Program, s: &Setup, win: &Window, v: &[i64]) -> Option<String> {
    let mut m = machine(s);
    let base = s.abs.unwrap_or(0);
    fresh(&mut m, s, win, v, base);
    if m.apply_annotation(s.req).is_err() {
        return None;
    }
    let mut pc = s.c.start + 1;
    while pc < s.c.end {
        if let Err(f) = crate::step::step(p, &mut m, &mut pc) {
            return Some(super::fault_text(&f));
        }
        if m.steps > 2_000_000 {
            return None;
        }
    }
    None
}

/// Facts for a loop that moves the pointer: where the pointer is (between the
/// start and the end of the string), which cells around it or behind it are 0,
/// what the rest of the string still satisfies, and, when the pointer only takes
/// a few places, what holds at each. Also a `decreases`.
fn learn_moving(s: &Setup, offs: &[i64], win: &Window, rows: &[WRow], label: &dyn Fn(i64) -> String) -> (Vec<String>, Option<String>) {
    let mut out = Vec::new();
    let Some(mark) = s.marks.iter().find(|(_, o)| **o == 0).map(|(m, _)| m.clone()) else {
        return (out, None);
    };
    let at = |k: i64| if k == 0 { mark.clone() } else { format!("{mark}{k:+}") };
    let ps: Vec<i64> = rows.iter().map(|r| r.ptr).collect();
    let (pmin, pmax) = (*ps.iter().min().unwrap(), *ps.iter().max().unwrap());
    // next0 of the start, on the tape as it was: where the string ends.
    let end: Vec<Option<i64>> = rows.iter().map(|r| (0..=win.hi).find(|&o| r.old[win.ix(o)] == 0)).collect();
    let have_end = end.iter().all(|e| e.is_some());
    let endv: Vec<i64> = end.iter().map(|e| e.unwrap_or(0)).collect();
    let e_txt = format!("old(next0({mark}))");
    out.push(format!("p>={}", at(pmin)));
    let mut dec = None;
    let rising = rows.windows(2).all(|w| w[0].sample != w[1].sample || w[1].ptr > w[0].ptr);
    let falling = rows.windows(2).all(|w| w[0].sample != w[1].sample || w[1].ptr < w[0].ptr);
    if have_end {
        let d = (0..rows.len()).map(|i| ps[i] - endv[i]).max().unwrap();
        let bound = if d == 0 { e_txt.clone() } else { format!("{e_txt}{d:+}") };
        out.push(format!("p<={bound}"));
        if rising {
            dec = Some(format!("decreases {bound}-p"));
        }
        if (0..rows.len()).all(|i| rows[i].now[win.ix(endv[i])] == 0) {
            out.push(format!("@({e_txt})=0"));
        }
    }
    out.push(format!("p<={}", at(pmax)));
    if dec.is_none() && rising {
        dec = Some(format!("decreases {}-p", at(pmax)));
    }
    if dec.is_none() && falling {
        dec = Some(format!("decreases p-({})", at(pmin)));
    }
    // Only cells the contract names may be read: its frame, and for a string the
    // cells from the start to the end of the string.
    let strings = !s.spans.is_empty() || !s.mod_spans.is_empty();
    let cell = |r: &WRow, o: i64| -> Option<i64> {
        let named = offs.contains(&o) || (strings && o >= 0 && (0..=win.hi).find(|&e| r.old[win.ix(e)] == 0).is_some_and(|e| o <= e));
        (named && o >= win.lo && o <= win.hi).then(|| r.now[win.ix(o)])
    };
    // Zero cells from a fixed place up to near the pointer: @S+a:p+b=0.
    for b in -8i64..=0 {
        let best = (-8i64..=4).find(|&a| {
            rows.iter().all(|r| ((a)..=(r.ptr + b)).all(|o| cell(r, o) == Some(0))) && rows.iter().any(|r| a <= r.ptr + b)
        });
        if let Some(a) = best {
            out.push(if b == 0 { format!("@{}:p=0", at(a)) } else { format!("@{}:p{b:+}=0", at(a)) });
        }
    }
    // Cells at a fixed distance from the pointer.
    for k in -8i64..=8 {
        let vals: Vec<Option<i64>> = rows.iter().map(|r| cell(r, r.ptr + k)).collect();
        if vals.iter().any(|v| v.is_none()) {
            continue;
        }
        let vals: Vec<i64> = vals.into_iter().flatten().collect();
        let name = if k == 0 { "@p".to_string() } else { format!("@(p{k:+})") };
        if vals.iter().all(|&v| v == vals[0]) {
            out.push(format!("{name}={}", vals[0]));
        } else if vals.iter().all(|&v| v <= 1) {
            out.push(format!("{name}<=1"));
        }
    }
    // The rest of the string, from the pointer on, keeps the bounds it started with.
    if have_end {
        for k in -1i64..=1 {
            let rest: Vec<Vec<i64>> = (0..rows.len()).map(|i| (rows[i].ptr + k..endv[i]).filter_map(|o| cell(&rows[i], o)).collect()).collect();
            if rest.iter().all(|v| v.is_empty()) {
                continue;
            }
            let all: Vec<i64> = rest.iter().flatten().copied().collect();
            let (lo, hi) = (*all.iter().min().unwrap(), *all.iter().max().unwrap());
            let from = if k == 0 { "p".to_string() } else { format!("p{k:+}") };
            if lo > 0 {
                out.push(format!("@{from}:{e_txt}-1>={lo}"));
                out.push(format!("@{from}:{e_txt}-1!=0"));
            }
            if hi < s.cfg.mask() as i64 {
                out.push(format!("@{from}:{e_txt}-1<={hi}"));
            }
        }
    }
    // A few places only: what holds at each.
    let mut places: Vec<i64> = ps.clone();
    places.sort();
    places.dedup();
    if places.len() > 1 && places.len() <= 3 {
        let sum: Vec<String> = places.iter().map(|&v| format!("(p={})", at(v))).collect();
        out.push(format!("{}=1", sum.join("+")));
        for &v in &places {
            let g = format!("(p={})", at(v));
            let these: Vec<&WRow> = rows.iter().filter(|r| r.ptr == v).collect();
            for &o in offs {
                let l = label(o);
                let now: Vec<i64> = these.iter().map(|r| r.now[win.ix(o)]).collect();
                let old: Vec<i64> = these.iter().map(|r| r.old[win.ix(o)]).collect();
                if now.iter().all(|&x| x == now[0]) {
                    out.push(format!("{g}<=({l}={})", now[0]));
                } else if now == old {
                    out.push(format!("{g}<=({l}=old({l}))"));
                }
                if old.iter().all(|&x| x != 0) {
                    out.push(format!("{g}<=(old({l})!=0)"));
                } else if old.iter().all(|&x| x == 0) {
                    out.push(format!("{g}<=(old({l})=0)"));
                }
            }
        }
    }
    (out, dec)
}

struct Var {
    text: String,
    vals: Vec<i64>,
    max: i64,
    now: bool,
}

fn learn(s: &Setup, offs: &[i64], rows: &[Row], label: &dyn Fn(i64) -> String) -> Vec<String> {
    let mut out = Vec::new();
    let n = rows.len();
    // Where the pointer is at the loop head.
    if rows.iter().all(|r| r.ptr == rows[0].ptr) {
        let k = rows[0].ptr;
        if let Some(a) = s.abs {
            out.push(format!("p={}", a + k));
        } else if let Some((m, _)) = s.marks.iter().find(|(_, o)| **o == 0) {
            out.push(if k == 0 { format!("p={m}") } else { format!("p={m}{k:+}") });
        }
    }
    let mut vars: Vec<Var> = Vec::new();
    for (k, &o) in offs.iter().enumerate() {
        vars.push(Var { text: label(o), vals: rows.iter().map(|r| r.now[k]).collect(), max: s.cfg.mask() as i64, now: true });
        vars.push(Var { text: format!("old({})", label(o)), vals: rows.iter().map(|r| r.old[k]).collect(), max: s.cfg.mask() as i64, now: false });
    }
    // 16-bit values kept in two cells named xl and xh.
    if s.cfg.cells == 8 {
        for (k, &o) in offs.iter().enumerate() {
            let l = label(o);
            if let Some(stem) = l.strip_suffix('l') {
                if let Some(h) = offs.iter().position(|&x| label(x) == format!("{stem}h")) {
                    let hl = format!("{stem}h");
                    vars.push(Var { text: format!("{l}+256*{hl}"), vals: rows.iter().map(|r| r.now[k] + 256 * r.now[h]).collect(), max: 65535, now: true });
                    vars.push(Var { text: format!("old({l})+256*old({hl})"), vals: rows.iter().map(|r| r.old[k] + 256 * r.old[h]).collect(), max: 65535, now: false });
                }
            }
        }
    }
    // Parentheses only around a sum (`al+256*ah`), not around `@(F+1)` or `old(x)`.
    let wrap = |t: &str| {
        let mut depth = 0;
        let top = t.chars().any(|ch| {
            match ch {
                '(' => depth += 1,
                ')' => depth -= 1,
                _ => {}
            }
            depth == 0 && (ch == '+' || ch == '-')
        });
        if top { format!("({t})") } else { t.to_string() }
    };
    for xi in 0..vars.len() {
        let x = &vars[xi];
        if !x.now {
            continue;
        }
        if x.vals.iter().all(|&v| v == x.vals[0]) {
            if x.max <= s.cfg.mask() as i64 {
                out.push(format!("{}={}", x.text, x.vals[0]));
            }
            continue;
        }
        let modulus = x.max + 1;
        let others: Vec<usize> = (0..vars.len()).filter(|&i| i != xi).collect();
        let mut simple = false;
        for k in 1..=2usize {
            if k == 2 && simple {
                break;
            }
            let combos: Vec<Vec<usize>> = if k == 1 {
                others.iter().map(|&i| vec![i]).collect()
            } else {
                let mut v = Vec::new();
                for a in 0..others.len() {
                    for b in a + 1..others.len() {
                        v.push(vec![others[a], others[b]]);
                    }
                }
                v
            };
            for combo in combos {
                for signs in 0..(1u32 << k) {
                    let sg: Vec<i64> = (0..k).map(|j| if signs >> j & 1 == 1 { -1 } else { 1 }).collect();
                    let sum = |r: usize| -> i64 { combo.iter().zip(&sg).map(|(&i, &g)| g * vars[i].vals[r]).sum() };
                    let c = x.vals[0] - sum(0);
                    if (0..n).all(|r| x.vals[r] - sum(r) == c) {
                        // Exactly: X = a ± b + c.
                        let mut e = String::new();
                        for (&i, &g) in combo.iter().zip(&sg).filter(|(_, g)| **g > 0).chain(combo.iter().zip(&sg).filter(|(_, g)| **g < 0)) {
                            let t = wrap(&vars[i].text);
                            if e.is_empty() {
                                e = if g > 0 { t } else { format!("0-{t}") };
                            } else {
                                e += &format!("{}{t}", if g > 0 { "+" } else { "-" });
                            }
                        }
                        if c > 0 {
                            e += &format!("+{c}");
                        } else if c < 0 {
                            e += &format!("-{}", -c);
                        }
                        if !e.starts_with("0-") {
                            out.push(format!("{}={e}", x.text));
                            simple = true;
                        }
                        continue;
                    }
                    let cm = c.rem_euclid(modulus);
                    if (0..n).all(|r| (x.vals[r] - sum(r) - cm).rem_euclid(modulus) == 0) {
                        // Mod 2^w: X = (a + (K-b) + c') % M, every part kept non-negative.
                        let mut parts = Vec::new();
                        let mut ks = 0i64;
                        for (&i, &g) in combo.iter().zip(&sg) {
                            let t = &vars[i].text;
                            if g > 0 {
                                parts.push(wrap(t));
                            } else {
                                let kk = (vars[i].max / modulus + 1) * modulus;
                                ks += kk;
                                parts.push(format!("({kk}-{})", wrap(t)));
                            }
                        }
                        let c2 = (cm - ks).rem_euclid(modulus);
                        if c2 != 0 {
                            parts.push(c2.to_string());
                        }
                        out.push(format!("{}=({})%{modulus}", x.text, parts.join("+")));
                        simple = true;
                    }
                }
            }
        }
    }
    // min and max of cells, old values and amounts consumed so far (old(c)-c).
    let mut terms: Vec<(String, Vec<i64>)> = Vec::new();
    for (k, &o) in offs.iter().enumerate() {
        let l = label(o);
        terms.push((l.clone(), rows.iter().map(|r| r.now[k]).collect()));
        terms.push((format!("old({l})"), rows.iter().map(|r| r.old[k]).collect()));
        let d: Vec<i64> = rows.iter().map(|r| r.old[k] - r.now[k]).collect();
        if d.iter().all(|&x| x >= 0) && d.iter().any(|&x| x != d[0]) {
            terms.push((format!("(old({l})-{l})"), d));
        }
    }
    for (k, &o) in offs.iter().enumerate() {
        let l = label(o);
        let x: Vec<i64> = rows.iter().map(|r| r.now[k]).collect();
        if x.iter().all(|&v| v == x[0]) {
            continue;
        }
        for a in 0..terms.len() {
            for b in 0..terms.len() {
                if a == b || terms[a].0 == l || terms[b].0 == l || terms[a].1 == x || terms[b].1 == x {
                    continue;
                }
                let (u, v) = (&terms[a].1, &terms[b].1);
                if a < b && (0..n).all(|r| x[r] == u[r].min(v[r])) {
                    out.push(format!("{l}=min({},{})", terms[a].0, terms[b].0));
                }
                if (0..n).any(|r| u[r] < v[r]) && (0..n).all(|r| x[r] == (u[r] - v[r]).max(0)) {
                    out.push(format!("{l}=max({}-{},0)", terms[a].0, terms[b].0));
                }
            }
        }
    }
    // A 0/1 cell that equals a comparison.
    for (k, &o) in offs.iter().enumerate() {
        let l = label(o);
        let x: Vec<i64> = rows.iter().map(|r| r.now[k]).collect();
        if !(x.contains(&0) && x.contains(&1) && x.iter().all(|&v| v <= 1)) {
            continue;
        }
        for a in 0..vars.len() {
            if vars[a].text == l {
                continue;
            }
            if (0..n).all(|r| x[r] == (vars[a].vals[r] != 0) as i64) {
                out.push(format!("{l}=({}!=0)", vars[a].text));
            }
            for b in 0..vars.len() {
                if a == b || vars[b].text == l {
                    continue;
                }
                let (u, v) = (&vars[a].vals, &vars[b].vals);
                if (0..n).all(|r| x[r] == (u[r] < v[r]) as i64) {
                    out.push(format!("{l}=({}<{})", vars[a].text, vars[b].text));
                } else if (0..n).all(|r| x[r] == (u[r] <= v[r]) as i64) {
                    out.push(format!("{l}=({}<={})", vars[a].text, vars[b].text));
                }
            }
        }
    }
    out
}

fn templates(p: &Program, ens: usize, s: &Setup, offs: &[i64], label: &dyn Fn(i64) -> String) -> Vec<String> {
    let names: Vec<String> = offs.iter().map(|&o| label(o)).collect();
    let mut out = Vec::new();
    for n in &names {
        out.push(format!("{n}=0"));
        out.push(format!("{n}=old({n})"));
        out.push(format!("{n}<=1"));
        out.push(format!("{n}<=old({n})"));
    }
    for a in &names {
        for b in &names {
            if a != b {
                out.push(format!("{a}+{b}=old({a})"));
                out.push(format!("{a}+{b}=old({a})+old({b})"));
                out.push(format!("{a}=(old({a})-{b})*(old({a})>{b})"));
            }
        }
    }
    // The ensures, with the cell a loop counts down replaced by how far it has got.
    for c in &p.annots[ens].conds {
        let t = &c.text;
        if t.starts_with("p=") {
            continue;
        }
        for n in &names {
            let from = format!("old({n})");
            if t.contains(&from) {
                out.push(t.replace(&from, &format!("(old({n})-{n})")));
            }
        }
    }
    let _ = s;
    out
}

/// The source with the loop's invariant set to these conditions.
fn with_invariant(p: &Program, src: &str, open: usize, old_inv: Option<usize>, decreases: Option<&str>, conds: &[String]) -> String {
    let mut body = conds.join(" ");
    if let Some(d) = decreases {
        body = if body.is_empty() { d.to_string() } else { format!("{body} {d}") };
    }
    let text = format!("{{invariant {body}}}");
    let offset = |line: u32, col: u32| -> usize {
        // Byte offset of a 1-based line and character column.
        let mut at = 0usize;
        for (i, l) in src.split('\n').enumerate() {
            if i + 1 == line as usize {
                return at + l.char_indices().nth((col - 1) as usize).map(|(b, _)| b).unwrap_or(l.len());
            }
            at += l.len() + 1;
        }
        src.len()
    };
    let pos = p.ops[open].pos;
    let after = offset(pos.line, pos.col) + 1;
    match old_inv {
        Some(a) => {
            let ap = p.annots[a].pos;
            let start = offset(ap.line, ap.col);
            let end = src[start..].find('}').map(|k| start + k + 1).unwrap_or(src.len());
            format!("{}{text}{}", &src[..start], &src[end..])
        }
        None => format!("{}{text}{}", &src[..after], &src[after..]),
    }
}

/// Prove the contract with these conditions as the loop's invariant, using the solver.
#[allow(clippy::too_many_arguments)]
fn check(p: &Program, src: &str, ci: usize, open: usize, old_inv: Option<usize>, decreases: Option<&str>, conds: &[String], cfg: &Config, opt: &Options) -> Option<Outcome> {
    let text = with_invariant(p, src, open, old_inv, decreases, conds);
    let q = Program::parse(&p.name, &text);
    if q.has_errors() || q.contracts.len() != p.contracts.len() {
        return None;
    }
    let s = Setup::new(&q, &q.contracts[ci], cfg).ok()?;
    let mut o = outcome(&q, ci);
    smt_any(&s, &smt_opt(opt), &mut o);
    Some(o)
}

/// The condition named in backquotes after `key`.
fn named<'a>(msg: &'a str, key: &str) -> Option<&'a str> {
    let i = msg.find(key)? + key.len();
    let rest = &msg[i..];
    let a = rest.find('`')? + 1;
    let b = rest[a..].find('`')?;
    Some(&rest[a..a + b])
}

/// Ok with conditions that make the contract prove, or Err with why not.
#[allow(clippy::too_many_arguments)]
fn houdini(
    p: &Program,
    src: &str,
    ci: usize,
    open: usize,
    old_inv: Option<usize>,
    decreases: Option<&str>,
    mut cs: Vec<String>,
    samples: &[Vec<i64>],
    win: &Window,
    cfg: &Config,
    opt: &Options,
    deadline: Instant,
) -> Result<Vec<String>, String> {
    // Drop what a sampled input breaks: run each sample with the candidates as the
    // invariant, and take out the condition that fails, until all pass.
    for v in samples {
        loop {
            if Instant::now() > deadline {
                return Err("out of time while running the samples".into());
            }
            let text = with_invariant(p, src, open, old_inv, decreases, &cs);
            let q = Program::parse(&p.name, &text);
            if q.has_errors() {
                return Err("a candidate did not parse".into());
            }
            let Ok(s) = Setup::new(&q, &q.contracts[ci], cfg) else { return Err("the contract changed shape".into()) };
            let Some(msg) = run_one(&q, &s, win, v) else { break };
            match named(&msg, "assertion {invariant").and_then(|_| named(&msg[msg.find("failed:").unwrap_or(0)..], "failed:")) {
                Some(x) if cs.iter().any(|y| y == x) => {
                    let x = x.to_string();
                    cs.retain(|y| *y != x);
                }
                _ => break,
            }
        }
    }
    // Houdini: the solver names a condition one pass may break (or that may not hold
    // when the loop is reached); take it out and try again.
    loop {
        if Instant::now() > deadline {
            return Err("out of time with the solver".into());
        }
        let Some(o) = check(p, src, ci, open, old_inv, decreases, &cs, cfg, opt) else {
            return Err("the candidates did not parse".into());
        };
        if o.status == "proved" {
            return Ok(cs);
        }
        let x = named(&o.message, "may break the invariant").or_else(|| named(&o.message, "is reached:"));
        match x {
            Some(x) if cs.iter().any(|y| y == x) => {
                let x = x.to_string();
                cs.retain(|y| *y != x);
            }
            _ => return Err(o.message),
        }
    }
}
