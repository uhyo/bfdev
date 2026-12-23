//! `bfdev prove`: show that a `{requires ...}` ... `{ensures ...}` contract holds
//! for every input.
//!
//! Two methods:
//! - exhaustive: run the code between the two annotations once for every value of
//!   the cells the contract names (filtered by the requires). With 8-bit cells and two
//!   or three free cells this is a complete proof, termination included.
//! - smt: execute the code symbolically and ask an SMT solver (z3 by default) to show
//!   every condition for all values. Loops are handled by their `{invariant ...}`,
//!   by summaries of clear/move/multiply loops, or as an "if" when one pass always
//!   clears the loop cell.
//!
//! Both methods use the same frame rule: the code may only touch the cells that the
//! contract names (in requires, ensures or modifies). Touching any other cell fails.

use crate::fast::Halt;
use crate::machine::{Config, Fault, Machine, Overflow, Watch};
use crate::source::{AnnKind, Addr, Annotation, Base, BinOp, Cmd, CmpOp, Cond, Contract, Expr, Lhs, OpKind, Pos, Program};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::Instant;

mod arr;
pub mod suggest;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Method {
    Auto,
    Exhaustive,
    Smt,
}

#[derive(Clone)]
pub struct Options {
    pub method: Method,
    /// Largest number of inputs the exhaustive method will try.
    pub max_cases: u64,
    /// Step limit for one input of the exhaustive method.
    pub max_steps: u64,
    /// Solver command line, reading SMT-LIB 2 on stdin.
    pub solver: String,
    /// Write each contract's SMT-LIB script to this directory.
    pub emit: Option<std::path::PathBuf>,
    /// Wall-clock limit for the exhaustive method on one contract, in seconds.
    pub timeout: f64,
    /// A short look with the solver (milliseconds per condition, no retries), when
    /// running every input is the fallback anyway.
    pub quick: Option<u64>,
    /// Remember proved contracts between runs (see `cache_dir`).
    pub cache: bool,
}

#[derive(Serialize, Clone, Debug)]
pub struct Value {
    pub name: String,
    pub value: i64,
}

#[derive(Serialize, Debug, Clone)]
pub struct Outcome {
    pub line: u32,
    pub col: u32,
    /// The `{requires ...}` text.
    pub contract: String,
    /// proved, failed or unknown.
    pub status: &'static str,
    /// exhaustive, smt or none.
    pub method: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cases: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub failing_cases: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conditions: Option<usize>,
    pub message: String,
    /// Where the failure happened.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub at: Option<Pos>,
    /// The input that shows the failure (cell values when the contract starts).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub inputs: Vec<Value>,
    /// SMT only: cell values at the point of failure, when they differ from the inputs.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub state: Vec<Value>,
    /// SMT only: inner contracts used as summaries (their {requires} positions).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub uses: Vec<Pos>,
    pub millis: u64,
    /// Proved in an earlier run, with the same code, contract and settings.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub cached: bool,
}

// ---------------------------------------------------------------- setup

/// What both methods need to know about one contract.
struct Setup<'a> {
    p: &'a Program,
    c: &'a Contract,
    req: &'a Annotation,
    ens: &'a Annotation,
    cfg: Config,
    /// Some(p0) when the requires fixes the pointer (`p=7`); None: the contract is
    /// position independent and everything is counted from where it starts.
    abs: Option<i64>,
    /// Marks known when the contract starts: name -> offset from the start.
    marks: HashMap<String, i64>,
    /// Marks set before the contract, placed by `p=F+k` in its requires: name -> offset.
    preset: Vec<(String, i64)>,
    names: crate::machine::FxMap<String, Addr>,
    /// The cells the contract names: offset -> label.
    frame: BTreeMap<i64, String>,
    modifies: Option<BTreeSet<i64>>,
    /// Cells the requires fixes to one value, and simple bounds.
    pinned: HashMap<i64, i64>,
    bounds: HashMap<i64, (i64, i64)>,
    /// Ranges in the requires whose ends are expressions (`@F:next0(F)-1!=0`): also
    /// part of the frame, with ends evaluated when the contract starts.
    spans: Vec<(Expr, Expr)>,
    /// `modifies @F:next0(F)`: ranges whose ends are expressions.
    mod_spans: Vec<(Expr, Expr)>,
}

type Err = (String, Option<Pos>);

impl<'a> Setup<'a> {
    fn new(p: &'a Program, c: &'a Contract, cfg: &Config) -> Result<Setup<'a>, Err> {
        let req = &p.annots[c.requires as usize];
        let ens = &p.annots[c.ensures as usize];
        let at = Some(req.pos);
        let abs = req.conds.iter().find_map(|c| match (&c.lhs, c.op) {
            (Lhs::Expr(Expr::Ptr), CmpOp::Eq) => c.rhs.constant(),
            _ => None,
        });
        let mut s = Setup {
            p,
            c,
            req,
            ens,
            cfg: cfg.clone(),
            abs,
            marks: HashMap::new(),
            preset: Vec::new(),
            names: p.names(),
            frame: BTreeMap::new(),
            modifies: None,
            pinned: HashMap::new(),
            bounds: HashMap::new(),
            spans: Vec::new(),
            mod_spans: req.modifies_spans.clone(),
        };
        for c in &req.conds {
            if let Lhs::Span(a, b) = &c.lhs {
                s.spans.push((a.clone(), b.clone()));
            }
        }
        // `p=F+3` places a mark set before the contract: F is 3 cells left of the start.
        for c in &req.conds {
            if let (Lhs::Expr(Expr::Ptr), CmpOp::Eq) = (&c.lhs, c.op) {
                if let Some((n, k)) = c.rhs.name_plus_const() {
                    if !s.names.contains_key(n) && !req.marks.iter().any(|(m, _)| m == n) && !s.marks.contains_key(n) {
                        s.marks.insert(n.to_string(), -k);
                        s.preset.push((n.to_string(), -k));
                    }
                }
            }
        }
        for (n, e) in &req.marks {
            let off = match e {
                None => 0,
                Some(e) => s.position(e, 0).map_err(|m| (format!("mark {n}: {m}"), at))?,
            };
            s.marks.insert(n.clone(), off);
        }
        // The frame: every cell the requires, the ensures and modifies name.
        let mut cells: Vec<i64> = Vec::new();
        for (ann, start) in [(req, true), (ens, false)] {
            for c in &ann.conds {
                s.cells_of_cond(c, start, &mut cells).map_err(|m| (m, Some(ann.pos)))?;
            }
        }
        for e in &req.olds {
            s.cells_of_expr(e, true, &mut cells).map_err(|m| (m, at))?;
        }
        for (a, b) in &req.reads {
            let (x, y) = (s.start_addr(a, true).map_err(|m| (m, at))?, s.start_addr(b, true).map_err(|m| (m, at))?);
            if y < x || y - x > 4096 {
                return Err((format!("`reads` range @{x}..@{y} is too large or reversed"), at));
            }
            cells.extend(x..=y);
        }
        s.spans.extend(req.reads_spans.iter().cloned());
        if let Some(list) = &req.modifies {
            let mut set = BTreeSet::new();
            for (a, b) in list {
                let (x, y) = (s.start_addr(a, true).map_err(|m| (m, at))?, s.start_addr(b, true).map_err(|m| (m, at))?);
                if y < x || y - x > 4096 {
                    return Err((format!("`modifies` range @{x}..@{y} is too large or reversed"), at));
                }
                for i in x..=y {
                    set.insert(i);
                    cells.push(i);
                }
            }
            s.modifies = Some(set);
        }
        for i in cells {
            let label = s.label(i);
            s.frame.insert(i, label);
        }
        // Fixed values and bounds from the requires.
        for c in &req.conds {
            let Some(v) = c.rhs.constant() else { continue };
            let offs: Vec<i64> = match &c.lhs {
                Lhs::Range(a, b) => match (s.start_addr(a, true), s.start_addr(b, true)) {
                    (Ok(x), Ok(y)) => (x..=y).collect(),
                    _ => continue,
                },
                Lhs::Expr(e) => match s.cell_of(e) {
                    Some(o) => vec![o],
                    None => continue,
                },
                Lhs::Span(..) => continue,
            };
            for o in offs {
                let b = s.bounds.entry(o).or_insert((0, cfg.mask() as i64));
                match c.op {
                    CmpOp::Eq => {
                        s.pinned.insert(o, v);
                    }
                    CmpOp::Le => b.1 = b.1.min(v),
                    CmpOp::Lt => b.1 = b.1.min(v - 1),
                    CmpOp::Ge => b.0 = b.0.max(v),
                    CmpOp::Gt => b.0 = b.0.max(v + 1),
                    CmpOp::Ne => {}
                }
            }
        }
        // Nothing in the region may read input, and in a position-independent
        // contract no condition may depend on where it runs.
        let mut stack: Vec<u32> = vec![c.requires];
        for i in c.start..=c.end {
            match p.ops[i].kind {
                OpKind::Cmd(Cmd::In) => {
                    return Err(("reads input with `,`; prove does not support input yet".into(), Some(p.ops[i].pos)));
                }
                OpKind::Assert(a) if s.abs.is_none() => {
                    let ann = &p.annots[a as usize];
                    if ann.kind == AnnKind::Requires && i != c.start {
                        stack.push(a);
                    }
                    let olds = &p.annots[*stack.last().unwrap() as usize].olds;
                    for c in &ann.conds {
                        let l = match &c.lhs {
                            Lhs::Expr(e) => s.degree(e, olds),
                            Lhs::Range(..) => Some(0),
                            Lhs::Span(a, b) => (s.degree(a, olds) == Some(1) && s.degree(b, olds) == Some(1)).then_some(0),
                        };
                        if l.is_none() || l != s.degree(&c.rhs, olds) {
                            return Err((
                                format!(
                                    "`{}` depends on where the contract runs; compare the pointer with a mark (p=F+2) or fix the start with `p=N` in the requires",
                                    c.text
                                ),
                                Some(ann.pos),
                            ));
                        }
                    }
                    if ann.kind == AnnKind::Ensures && i != c.end {
                        stack.pop();
                    }
                }
                _ => {}
            }
        }
        Ok(s)
    }

    /// How an expression moves when the whole contract is shifted: 0 for values,
    /// 1 for positions. None when it mixes them in a way that depends on the start.
    fn degree(&self, e: &Expr, olds: &[Expr]) -> Option<i32> {
        Some(match e {
            Expr::Int(_) | Expr::Cell | Expr::Steps | Expr::Out | Expr::Read | Expr::Last => 0,
            Expr::Ptr => 1,
            Expr::At(a) => {
                if a.base == Base::Abs {
                    return None;
                }
                0
            }
            Expr::Name(n) => {
                if let Some(a) = self.names.get(n) {
                    if a.base == Base::Abs {
                        return None;
                    }
                    0
                } else {
                    1
                }
            }
            Expr::OldRef(k) => self.degree(olds.get(*k as usize)?, olds)?,
            Expr::Pos(a) => {
                if a.base == Base::Abs {
                    return None;
                }
                1
            }
            Expr::Next0(x) | Expr::Prev0(x) => {
                if self.degree(x, olds)? != 1 {
                    return None;
                }
                1
            }
            Expr::AtPos(x) => {
                if self.degree(x, olds)? != 1 {
                    return None;
                }
                0
            }
            Expr::Old(x) => self.degree(x, olds)?,
            Expr::Neg(x) => -self.degree(x, olds)?,
            Expr::Bin(op, a, b) => {
                let (x, y) = (self.degree(a, olds)?, self.degree(b, olds)?);
                match op {
                    BinOp::Add => x + y,
                    BinOp::Sub => x - y,
                    _ if x == 0 && y == 0 => 0,
                    _ => return None,
                }
            }
            Expr::Cmp(_, a, b) => {
                if self.degree(a, olds)? != self.degree(b, olds)? {
                    return None;
                }
                0
            }
            Expr::Ite(c, a, b) => {
                let (x, y) = (self.degree(a, olds)?, self.degree(b, olds)?);
                if self.degree(c, olds)? != 0 || x != y {
                    return None;
                }
                x
            }
        })
    }

    /// Offset of a position expression such as `p`, `p-3`, `F+2` (at pointer `ptr`).
    fn position(&self, e: &Expr, ptr: i64) -> Result<i64, String> {
        match e {
            Expr::Ptr => Ok(ptr),
            Expr::Bin(op @ (BinOp::Add | BinOp::Sub), a, b) if b.constant().is_some() => {
                let k = b.constant().unwrap();
                let base = self.position(a, ptr)?;
                Ok(if *op == BinOp::Add { base + k } else { base - k })
            }
            Expr::Name(n) if !self.names.contains_key(n) => {
                self.marks.get(n).copied().ok_or_else(|| format!("`{n}` is not known when the contract starts"))
            }
            e => match (e.constant(), self.abs) {
                (Some(v), Some(p0)) => Ok(v - p0),
                _ => Err("prove needs a position like p, p-3 or F+2 here".into()),
            },
        }
    }

    /// Offset (from the start) of an address, resolved when the contract starts.
    fn start_addr(&self, a: &Addr, allow_ptr: bool) -> Result<i64, String> {
        resolve(a, self.abs, &self.marks, &self.names, if allow_ptr { Some(0) } else { None })
    }

    /// The cell an expression reads directly, if it is just one cell.
    fn cell_of(&self, e: &Expr) -> Option<i64> {
        match e {
            Expr::Cell => Some(0),
            Expr::At(a) => self.start_addr(a, true).ok(),
            Expr::Name(n) => self.names.get(n).and_then(|a| self.start_addr(a, false).ok()),
            _ => None,
        }
    }

    fn cells_of_cond(&self, c: &Cond, start: bool, out: &mut Vec<i64>) -> Result<(), String> {
        match &c.lhs {
            Lhs::Range(a, b) => {
                let (x, y) = (self.start_addr(a, start)?, self.start_addr(b, start)?);
                if y < x || y - x > 4096 {
                    return Err(format!("`{}`: the range is too large or reversed", c.text));
                }
                out.extend(x..=y);
            }
            Lhs::Expr(e) => self.cells_of_expr(e, start, out)?,
            Lhs::Span(..) => {}
        }
        self.cells_of_expr(&c.rhs, start, out)
    }

    fn cells_of_expr(&self, e: &Expr, start: bool, out: &mut Vec<i64>) -> Result<(), String> {
        let mut err = None;
        e.walk(&mut |x| {
            let r = match x {
                Expr::Cell if start => Ok(Some(0)),
                Expr::Cell => Err("`c` in an {ensures} means a different cell for each input; name the cell instead".to_string()),
                Expr::At(a) if a.base == Base::Ptr && !start => {
                    Err("an {ensures} cannot use @+N (it moves with the pointer); name the cell with a mark or layout name".to_string())
                }
                Expr::At(a) => self.start_addr(a, start).map(Some),
                Expr::Name(n) => match self.names.get(n) {
                    Some(a) => self.start_addr(a, false).map(Some),
                    None => Ok(None),
                },
                _ => Ok(None),
            };
            match r {
                Ok(Some(o)) => out.push(o),
                Ok(None) => {}
                Err(m) => err = err.take().or(Some(m)),
            }
        });
        err.map_or(Ok(()), Err)
    }

    /// A readable name for a cell: its layout name, or an address from the contract's mark.
    fn label(&self, off: i64) -> String {
        for (n, a) in &self.p.layout {
            if self.start_addr(a, false).ok() == Some(off) {
                return n.clone();
            }
        }
        if let Some(p0) = self.abs {
            return format!("@{}", p0 + off);
        }
        match self.req.marks.first().map(|(m, _)| m).or(self.preset.first().map(|(m, _)| m)) {
            Some(m) => {
                let o = off - self.marks[m];
                if o == 0 { format!("@{m}") } else { format!("@{m}{o:+}") }
            }
            None => format!("@{off:+} (from the start)"),
        }
    }
}

/// Resolve an address to an offset from the contract's start. `ptr` is the
/// pointer's offset (None where pointer-relative addresses are not allowed).
fn resolve(a: &Addr, abs: Option<i64>, marks: &HashMap<String, i64>, names: &crate::machine::FxMap<String, Addr>, ptr: Option<i64>) -> Result<i64, String> {
    fn go(a: &Addr, abs: Option<i64>, marks: &HashMap<String, i64>, names: &crate::machine::FxMap<String, Addr>, ptr: Option<i64>, depth: u32) -> Result<i64, String> {
        match &a.base {
            Base::Abs => match abs {
                Some(p0) => Ok(a.off - p0),
                None => Err(format!(
                    "@{} is a fixed cell, but the contract starts wherever its mark is; count from the mark, or fix the start with `p=N` in the requires",
                    a.off
                )),
            },
            Base::Ptr => ptr.map(|p| p + a.off).ok_or_else(|| "@+N cannot be used here; name the cell".to_string()),
            Base::Name(n) => {
                if let Some(o) = marks.get(n) {
                    return Ok(o + a.off);
                }
                match names.get(n) {
                    Some(t) if depth < 8 => go(t, abs, marks, names, ptr, depth + 1).map(|v| v + a.off),
                    _ => Err(format!(
                        "`{n}` is not known when the contract starts; set it in the requires ({{requires mark {n} ...}}), or say where it is with p={n}+k"
                    )),
                }
            }
        }
    }
    go(a, abs, marks, names, ptr, 0)
}

fn fault_text(f: &Fault) -> String {
    f.message()
}

fn show(vals: &[Value]) -> String {
    vals.iter().map(|v| format!("{}={}", v.name, v.value)).collect::<Vec<_>>().join(" ")
}

// ---------------------------------------------------------------- driver

pub fn prove(p: &Program, cfg: &Config, opt: &Options, only_line: Option<u32>) -> Vec<Outcome> {
    let pos_of = |i: usize| p.annots[p.contracts[i].requires as usize].pos;
    let mut todo: Vec<usize> = (0..p.contracts.len()).filter(|&i| only_line.is_none_or(|l| pos_of(i).line == l)).rev().collect();
    let mut done: BTreeMap<usize, Outcome> = BTreeMap::new();
    // A contract with the same code and the same annotations as one already proved
    // has the same proof: its outcome is reused (BF has no functions, so a routine
    // used twice is written twice).
    let mut seen: HashMap<String, usize> = HashMap::new();
    while let Some(i) = todo.pop() {
        if done.contains_key(&i) {
            continue;
        }
        let key = contract_key(p, i);
        let o = match seen.get(&key).and_then(|&j| done.get(&j).map(|o| (j, o))) {
            Some((j, oj)) if oj.status != "failed" => reuse(p, i, j, oj),
            _ => {
                seen.insert(key.clone(), i);
                let file = opt.cache.then(|| cache_file(p, i, &key, cfg, opt)).flatten();
                match file.as_ref().and_then(|f| cache_load(p, i, f)) {
                    Some(o) => o,
                    None => {
                        let o = prove_one(p, i, cfg, opt);
                        if let Some(f) = &file {
                            cache_store(p, i, f, &o);
                        }
                        o
                    }
                }
            }
        };
        // A proof that used an inner contract holds only if that one is proved too.
        for u in &o.uses {
            if let Some(j) = (0..p.contracts.len()).find(|&j| pos_of(j) == *u) {
                todo.push(j);
            }
        }
        done.insert(i, o);
    }
    loop {
        let mut changed = false;
        let status: HashMap<(u32, u32), &'static str> = done.values().map(|o| ((o.line, o.col), o.status)).collect();
        for o in done.values_mut() {
            if o.status != "proved" {
                continue;
            }
            if let Some(u) = o.uses.iter().find(|u| status.get(&(u.line, u.col)) != Some(&"proved")) {
                o.status = "unknown";
                o.message = format!("{}, but it relies on the contract at {}:{}, which is not proved", o.message, u.line, u.col);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    done.into_values().collect()
}

/// What a contract's proof depends on: its commands and annotations as parsed, and
/// which `+`/`-` may not wrap. Positions and the source text around it do not count.
fn contract_key(p: &Program, i: usize) -> String {
    use std::fmt::Write as _;
    let c = &p.contracts[i];
    let mut k = String::new();
    for j in c.start..=c.end {
        match p.ops[j].kind {
            OpKind::Cmd(cmd) => k.push(cmd.ch()),
            OpKind::Marker => k.push('#'),
            OpKind::Assert(a) => {
                let n = &p.annots[a as usize];
                let _ = write!(
                    k,
                    "{{{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}}}",
                    n.kind, n.conds, n.marks, n.modifies, n.modifies_spans, n.reads, n.reads_spans, n.decreases, n.olds, n.keep, n.keep_spans
                );
            }
        }
        if p.checked.get(j).copied().unwrap_or(false) {
            k.push('!');
        }
    }
    k
}

/// The outcome of contract i, taken from contract j with the same key: the contracts
/// inside it are the ones at the same place relative to i.
fn reuse(p: &Program, i: usize, j: usize, oj: &Outcome) -> Outcome {
    let (ci, cj) = (&p.contracts[i], &p.contracts[j]);
    let pos = |k: usize| p.annots[p.contracts[k].requires as usize].pos;
    let shift = |u: &Pos| -> Option<Pos> {
        let k = (0..p.contracts.len()).find(|&k| pos(k) == *u)?;
        let start = p.contracts[k].start + ci.start - cj.start;
        (0..p.contracts.len()).find(|&m| p.contracts[m].start == start).map(pos)
    };
    let (pi, pj) = (pos(i), pos(j));
    let mut o = oj.clone();
    o.line = pi.line;
    o.col = pi.col;
    o.contract = p.annots[ci.requires as usize].text.clone();
    o.uses = oj.uses.iter().filter_map(|u| shift(u)).collect();
    o.at = None;
    o.inputs.clear();
    o.state.clear();
    o.millis = 0;
    let what = if oj.status == "proved" { "proved there" } else { "not proved there" };
    o.message = format!("the same code and contract as {}:{}, {what}", pj.line, pj.col);
    o
}

fn prove_one(p: &Program, i: usize, cfg: &Config, opt: &Options) -> Outcome {
    let c = &p.contracts[i];
    let req = &p.annots[c.requires as usize];
    let t0 = Instant::now();
    let mut o = Outcome {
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
    };
    match Setup::new(p, c, cfg) {
        Err((m, at)) => {
            o.message = m;
            o.at = at;
        }
        Ok(s) => {
            let mut done = false;
            // auto: a handful of inputs are quickest to just run. Otherwise the solver
            // goes first (it is usually far faster), and running every input is the
            // fallback when it cannot decide. Loop invariants and contracts inside
            // were written for the solver, so such a contract always tries it first.
            let has_inv = (c.start + 1..c.end).any(|i| {
                matches!(p.ops[i].kind, OpKind::Assert(a) if matches!(p.annots[a as usize].kind, AnnKind::Invariant | AnnKind::Requires))
            });
            let small = !has_inv && input_count(&s).is_some_and(|n| n <= SMALL);
            if opt.method == Method::Auto && !small {
                // When every input can be run afterwards, the solver gets a short look.
                let fits = input_count(&s).is_some_and(|n| n <= opt.max_cases as u128);
                let quick = Options { quick: if fits { Some(QUICK_MS) } else { None }, ..opt.clone() };
                smt_checked(&s, &quick, &mut o, false);
                done = o.status != "unknown";
                if !done {
                    let why = std::mem::take(&mut o.message);
                    let (at, conds, uses) = (o.at.take(), o.conditions.take(), std::mem::take(&mut o.uses));
                    if exhaustive(&s, opt, &mut o).is_ok() {
                        if o.status == "proved" {
                            o.message = format!("{} (the solver could not decide it: {why})", o.message);
                        } else if o.status == "unknown" && fits {
                            // Running every input ran out of time too: give the solver its full time.
                            o.at = None;
                            o.conditions = None;
                            o.uses.clear();
                            smt_checked(&s, opt, &mut o, false);
                        }
                        done = true;
                    } else {
                        o.method = "smt";
                        o.message = why;
                        o.at = at;
                        o.conditions = conds;
                        o.uses = uses;
                        done = true;
                    }
                }
            }
            if !done && opt.method != Method::Smt {
                match exhaustive(&s, opt, &mut o) {
                    Ok(()) => done = true,
                    Err(u128::MAX) if opt.method == Method::Exhaustive => {
                        o.message =
                            "the contract names a range whose length depends on the input, so its inputs cannot all be tried; use --method smt".into();
                        done = true;
                    }
                    Err(n) if opt.method == Method::Exhaustive => {
                        o.message = format!(
                            "{} inputs would have to be tried, more than --max-cases {}; use --method smt",
                            group(n),
                            group(opt.max_cases as u128)
                        );
                        done = true;
                    }
                    Err(_) => {}
                }
            }
            if !done {
                smt_checked(&s, opt, &mut o, opt.method == Method::Smt);
            }
        }
    }
    o.millis = t0.elapsed().as_millis() as u64;
    o
}

fn group(n: u128) -> String {
    let s = n.to_string();
    let mut r = String::new();
    for (i, ch) in s.chars().enumerate() {
        if i > 0 && (s.len() - i) % 3 == 0 {
            r.push(',');
        }
        r.push(ch);
    }
    r
}

// ---------------------------------------------------------------- cache

/// Where proved contracts are remembered: $BFDEV_CACHE (`off` turns it off), else
/// $XDG_CACHE_HOME/bfdev/proofs, else ~/.cache/bfdev/proofs.
fn cache_dir() -> Option<std::path::PathBuf> {
    use std::path::PathBuf;
    match std::env::var_os("BFDEV_CACHE") {
        Some(v) if v == "off" || v.is_empty() => None,
        Some(v) => Some(PathBuf::from(v)),
        None => std::env::var_os("XDG_CACHE_HOME")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))
            .map(|d| d.join("bfdev").join("proofs")),
    }
}

/// The cache file for contract i. The name is a hash of everything the outcome
/// depends on: the contract's code and annotations, what the names and marks it
/// uses stand for, the cell settings, the method, and this build of bfdev.
fn cache_file(p: &Program, i: usize, key: &str, cfg: &Config, opt: &Options) -> Option<std::path::PathBuf> {
    use std::fmt::Write as _;
    use std::hash::{Hash, Hasher};
    let dir = cache_dir()?;
    let s = Setup::new(p, &p.contracts[i], cfg).ok()?;
    let mut k = String::from(key);
    let sorted = |m: &HashMap<String, i64>| m.iter().map(|(a, b)| (a.clone(), *b)).collect::<BTreeMap<_, _>>();
    let names: BTreeMap<String, String> = s.names.iter().map(|(a, b)| (a.clone(), format!("{b:?}"))).collect();
    let pinned: BTreeMap<i64, i64> = s.pinned.iter().map(|(a, b)| (*a, *b)).collect();
    let bounds: BTreeMap<i64, (i64, i64)> = s.bounds.iter().map(|(a, b)| (*a, *b)).collect();
    let _ = write!(
        k,
        "|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        s.abs, sorted(&s.marks), s.preset, names, s.frame, s.modifies, pinned, bounds, s.spans, s.mod_spans, (cfg.cells, &cfg.overflow, &cfg.eof, cfg.negative)
    );
    let exe = std::env::current_exe().ok().and_then(|e| std::fs::metadata(e).ok());
    let _ = write!(
        k,
        "|{:?}|{}|{}|{:?}|{:?}",
        opt.method,
        opt.solver.split_whitespace().next().unwrap_or(""),
        env!("CARGO_PKG_VERSION"),
        exe.as_ref().map(|m| m.len()),
        exe.and_then(|m| m.modified().ok())
    );
    let mut name = String::new();
    for salt in [0u8, 1] {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        salt.hash(&mut h);
        k.hash(&mut h);
        let _ = write!(name, "{:016x}", h.finish());
    }
    Some(dir.join(format!("{name}.json")))
}

#[derive(Serialize, serde::Deserialize)]
struct Cached {
    method: String,
    message: String,
    cases: Option<u64>,
    conditions: Option<usize>,
    /// Inner contracts used, as the distance of their first op from this one's.
    uses: Vec<usize>,
    millis: u64,
}

fn cache_load(p: &Program, i: usize, f: &std::path::Path) -> Option<Outcome> {
    let e: Cached = serde_json::from_str(&std::fs::read_to_string(f).ok()?).ok()?;
    let c = &p.contracts[i];
    let req = &p.annots[c.requires as usize];
    let uses = e
        .uses
        .iter()
        .map(|d| p.contracts.iter().find(|x| x.start == c.start + d).map(|x| p.annots[x.requires as usize].pos))
        .collect::<Option<Vec<_>>>()?;
    Some(Outcome {
        line: req.pos.line,
        col: req.pos.col,
        contract: req.text.clone(),
        status: "proved",
        method: if e.method == "smt" { "smt" } else { "exhaustive" },
        cases: e.cases,
        failing_cases: None,
        conditions: e.conditions,
        message: format!("{} (in an earlier run that took {}ms; the code and contract are unchanged)", e.message, e.millis),
        at: None,
        inputs: Vec::new(),
        state: Vec::new(),
        uses,
        millis: 0,
        cached: true,
    })
}

/// Only proofs are kept: a failure or an undecided contract is looked at again.
fn cache_store(p: &Program, i: usize, f: &std::path::Path, o: &Outcome) {
    if o.status != "proved" {
        return;
    }
    let c = &p.contracts[i];
    let pos = |x: &Contract| p.annots[x.requires as usize].pos;
    let Some(uses) = o.uses.iter().map(|u| p.contracts.iter().find(|x| pos(x) == *u).map(|x| x.start - c.start)).collect::<Option<Vec<_>>>() else {
        return;
    };
    let e = Cached { method: o.method.to_string(), message: o.message.clone(), cases: o.cases, conditions: o.conditions, uses, millis: o.millis };
    let Some(dir) = f.parent() else { return };
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    // Write and rename, so that a run alongside never reads half a file.
    let tmp = dir.join(format!(".{}.{}", std::process::id(), f.file_name().and_then(|n| n.to_str()).unwrap_or("x")));
    if std::fs::write(&tmp, serde_json::to_string(&e).unwrap_or_default()).is_ok() {
        let _ = std::fs::rename(&tmp, f);
    }
}

// ---------------------------------------------------------------- exhaustive

/// Contracts with at most this many inputs are run input by input before the solver is tried.
const SMALL: u128 = 4096;
/// Milliseconds per condition for the solver's short look.
const QUICK_MS: u64 = 3000;

/// The values each frame cell may take, and how many inputs that makes.
fn domains(s: &Setup) -> (Vec<(i64, i64)>, u128) {
    let max = s.cfg.mask() as i64;
    let doms: Vec<(i64, i64)> = s
        .frame
        .keys()
        .map(|i| match s.pinned.get(i) {
            Some(&v) => (v, v),
            None => {
                let (a, b) = s.bounds.get(i).copied().unwrap_or((0, max));
                (a.max(0), b.min(max))
            }
        })
        .collect();
    let mut total: u128 = 1;
    for &(a, b) in &doms {
        if b < a {
            total = 0;
            break;
        }
        total = total.saturating_mul((b - a + 1) as u128);
    }
    (doms, total)
}

/// How many inputs the exhaustive method would run; None when it cannot list them.
fn input_count(s: &Setup) -> Option<u128> {
    if !s.spans.is_empty() || !s.mod_spans.is_empty() {
        return None;
    }
    Some(domains(s).1)
}

/// The cells (relative to the start) that the ops from..to touch, when the pointer
/// position of every op is known in advance: every loop ends where it started.
fn touched(p: &Program, from: usize, to: usize) -> Option<BTreeSet<i64>> {
    let mut off = 0i64;
    let mut stack = Vec::new();
    let mut out = BTreeSet::new();
    for op in &p.ops[from..to] {
        match op.kind {
            OpKind::Cmd(Cmd::Left) => off -= 1,
            OpKind::Cmd(Cmd::Right) => off += 1,
            OpKind::Cmd(Cmd::Open) => {
                out.insert(off);
                stack.push(off);
            }
            OpKind::Cmd(Cmd::Close) => {
                out.insert(off);
                if stack.pop() != Some(off) {
                    return None;
                }
            }
            OpKind::Cmd(_) => {
                out.insert(off);
            }
            _ => {}
        }
    }
    stack.is_empty().then_some(out)
}

/// Ok when it ran (o is filled in); Err(number of inputs) when there are too many.
fn exhaustive(s: &Setup, opt: &Options, o: &mut Outcome) -> Result<(), u128> {
    exhaustive_with(s, opt, o, None)
}

/// `only`: run just this input (one value per frame cell, in offset order).
fn exhaustive_with(s: &Setup, opt: &Options, o: &mut Outcome, only: Option<Vec<i64>>) -> Result<(), u128> {
    if !s.spans.is_empty() || !s.mod_spans.is_empty() {
        // The number of cells depends on the input: there is no finite list to try.
        return Err(u128::MAX);
    }
    let p = s.p;
    let offs: Vec<i64> = s.frame.keys().copied().collect();
    let (doms, total) = match only {
        Some(v) => (v.iter().map(|&x| (x, x)).collect(), 1),
        None => domains(s),
    };
    if total > opt.max_cases as u128 {
        return Err(total);
    }
    o.method = "exhaustive";
    let (lo, hi) = (*offs.first().unwrap_or(&0), *offs.last().unwrap_or(&0));
    // A position-independent contract runs at 0 with the tape open to the left, so
    // that cell numbers in messages count from where it starts.
    let base = s.abs.unwrap_or(0);
    let mut cfg = s.cfg.clone();
    if s.abs.is_none() {
        cfg.negative = true;
    }
    cfg.timeout = None;
    cfg.max_steps = None;
    let mut m = Machine::new(cfg, Vec::new());
    m.names = s.names.clone();
    let wlo = (base + lo).min(base);
    let whi = (base + hi).max(base);
    let mut inside = vec![false; (hi - lo + 1).max(1) as usize];
    for i in &offs {
        inside[(i - lo) as usize] = true;
    }
    let watch = Watch { lo: base + lo, inside, hit: std::cell::Cell::new(None) };
    let in_frame = |w: &Watch, i: i64| w.contains(i);
    let canns = crate::cann::compile_all(p, &mut m);
    let mut undo = Vec::new();
    // When every cell the body touches is known in advance and named by the
    // contract, the optimizing interpreter can run it without watching each step.
    // Otherwise, when the contract names one unbroken range of cells, it runs with
    // a check that each op stays inside it.
    let fixed = touched(p, s.c.start + 1, s.c.end).is_some_and(|t| t.iter().all(|o| watch.contains(base + o)));
    let range = watch.inside.iter().all(|&b| b);
    let window = if fixed { (i64::MIN, i64::MAX) } else { (watch.lo, watch.lo + watch.inside.len() as i64 - 1) };
    let mut fast = (fixed || range)
        .then(|| {
            let wrap = m.cfg.overflow == crate::machine::Overflow::Wrap;
            // The requires and ensures are annotations, so the body starts and ends
            // on op boundaries of its own.
            let ir = crate::fast::compile(p, wrap, m.cfg.negative, &Default::default());
            let entry = ir.iter().position(|o| o.src as usize == s.c.start).map_or(ir.len(), |k| k + 1);
            let stop = ir.iter().position(|o| o.src as usize == s.c.end).unwrap_or(ir.len());
            let mut ex = crate::fast::Exec::new(ir, None, false);
            ex.window = window;
            (ex, entry, stop)
        });
    let mut vals: Vec<i64> = doms.iter().map(|d| d.0).collect();
    let (mut ran, mut failing) = (0u64, 0u64);
    let t0 = Instant::now();
    let mut stopped = false;
    let mut tried = 0u64;
    let mut first: Option<(String, Option<Pos>, Vec<Value>)> = None;
    let describe = |i: i64| -> String {
        let off = i - base;
        s.frame.get(&off).cloned().unwrap_or_else(|| s.label(off))
    };
    if total > 0 {
        'cases: loop {
            // Fresh state for this input.
            macro_rules! fresh {
                () => {
                    for i in wlo..=whi {
                        let _ = m.poke(i, 0);
                    }
                    for (k, &off) in offs.iter().enumerate() {
                        let _ = m.poke(base + off, vals[k] as u32);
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
                };
            }
            fresh!();
            let inputs = || {
                offs.iter()
                    .zip(&vals)
                    .filter(|(off, _)| !s.pinned.contains_key(off))
                    .map(|(off, v)| Value { name: s.frame[off].clone(), value: *v })
                    .collect::<Vec<_>>()
            };
            let mut fail: Option<(String, Option<Pos>)> = None;
            match m.apply_annotation(s.req) {
                Err(_) => {}
                Ok(()) => {
                    ran += 1;
                    m.watch = Some(Watch { lo: watch.lo, inside: watch.inside.clone(), hit: std::cell::Cell::new(None) });
                    // The optimizing interpreter decides pass or fail; a failure is run
                    // again one command at a time for the exact message and place.
                    let mut clean = false;
                    if let Some((ex, entry, stop)) = fast.as_mut() {
                        ex.ip = *entry;
                        ex.stop = *stop;
                        m.cfg.max_steps = Some(opt.max_steps.saturating_add(1));
                        let h = if fixed { ex.run::<false>(&mut m, p, false, false) } else { ex.run_window(&mut m, p) };
                        m.cfg.max_steps = None;
                        clean = matches!(h, Halt::End) && m.steps <= opt.max_steps && m.watch.as_ref().unwrap().hit.get().is_none();
                        if !clean {
                            fresh!();
                            let _ = m.apply_annotation(s.req);
                            m.watch = Some(Watch { lo: watch.lo, inside: watch.inside.clone(), hit: std::cell::Cell::new(None) });
                        }
                    }
                    let mut pc = if clean { s.c.end } else { s.c.start + 1 };
                    while pc < s.c.end {
                        let op = p.ops[pc];
                        if let OpKind::Cmd(Cmd::Inc | Cmd::Dec | Cmd::Out | Cmd::Open | Cmd::Close) = op.kind {
                            if !in_frame(m.watch.as_ref().unwrap(), m.ptr()) {
                                fail = Some((
                                    format!("touches {}, which the contract does not name (add it to the requires, or to modifies)", describe(m.ptr())),
                                    Some(op.pos),
                                ));
                                break;
                            }
                        }
                        if let OpKind::Assert(a) = op.kind {
                            // Compiled annotations are much faster in hot loops.
                            if crate::cann::apply(&mut m, &canns[a as usize], &mut undo) {
                                if let Some(i) = m.watch.as_ref().unwrap().hit.get() {
                                    fail = Some((format!("an annotation reads {}, which the contract does not name", describe(i)), Some(op.pos)));
                                    break;
                                }
                                pc += 1;
                                continue;
                            }
                        }
                        if let Err(f) = crate::step::step(p, &mut m, &mut pc) {
                            fail = Some((fault_text(&f), Some(op.pos)));
                            break;
                        }
                        if let Some(i) = m.watch.as_ref().unwrap().hit.get() {
                            fail = Some((format!("an annotation reads {}, which the contract does not name", describe(i)), Some(op.pos)));
                            break;
                        }
                        if m.steps > opt.max_steps {
                            fail = Some((format!("did not finish within {} steps (raise it with --max-steps)", group(opt.max_steps as u128)), Some(op.pos)));
                            break;
                        }
                    }
                    if fail.is_none() {
                        if let Err(f) = m.apply_annotation(s.ens) {
                            fail = Some((fault_text(&f), Some(s.ens.pos)));
                        } else if let Some(i) = m.watch.as_ref().unwrap().hit.get() {
                            fail = Some((format!("the ensures reads {}, which the contract does not name", describe(i)), Some(s.ens.pos)));
                        }
                    }
                }
            }
            if let Some((msg, at)) = fail {
                failing += 1;
                if first.is_none() {
                    first = Some((msg, at, inputs()));
                }
            }
            tried += 1;
            if tried % 1024 == 0 && t0.elapsed().as_secs_f64() > opt.timeout {
                stopped = true;
                break 'cases;
            }
            // Next input.
            let mut k = 0;
            loop {
                if k == vals.len() {
                    break 'cases;
                }
                if vals[k] < doms[k].1 {
                    vals[k] += 1;
                    break;
                }
                vals[k] = doms[k].0;
                k += 1;
            }
        }
    }
    m.watch = None;
    o.cases = Some(ran);
    match first {
        None if stopped => {
            o.message = format!(
                "stopped after {} of up to {} inputs (all passed so far) at the {}s limit; raise it with --timeout, or prove it with --method smt (its loops need {{invariant ...}})",
                group(ran as u128),
                group(total),
                opt.timeout
            );
        }
        None if ran == 0 => {
            o.message = "no input satisfies the requires, so there is nothing to prove".into();
        }
        None => {
            o.status = "proved";
            o.message = format!("ran all {} inputs that satisfy the requires", group(ran as u128));
        }
        Some((msg, at, inputs)) => {
            o.status = "failed";
            o.failing_cases = Some(failing);
            o.message = format!("fails for {} of {} inputs; first: {}: {msg}", group(failing as u128), group(ran as u128), show(&inputs));
            o.at = at;
            o.inputs = inputs;
        }
    }
    Ok(())
}

// ---------------------------------------------------------------- smt

struct Solver {
    child: Child,
    inp: ChildStdin,
    out: BufReader<ChildStdout>,
    log: Option<String>,
    /// The command, to start a fresh solver for a check the running one gave up on.
    cmd: String,
    /// Everything sent outside checks (declarations and definitions).
    base: String,
    in_check: bool,
    /// Try a check the running solver gave up on once more in a fresh one.
    retry: bool,
    /// For a short look: after this moment every check answers unknown.
    deadline: Option<Instant>,
}

enum Answer {
    Valid,
    Counter(Vec<i128>),
    Unknown(String),
}

impl Solver {
    fn start(cmd: &str, log: bool, logic: Option<&str>, quick: Option<u64>) -> Result<Solver, String> {
        let parts: Vec<&str> = cmd.split_whitespace().collect();
        let (prog, args) = parts.split_first().ok_or("empty --solver command")?;
        let mut child = Command::new(prog)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot start the SMT solver `{cmd}`: {e}. Install a recent z3 (e.g. `pip install z3-solver` or `brew install z3`) or pass --solver"))?;
        let inp = child.stdin.take().unwrap();
        let out = BufReader::new(child.stdout.take().unwrap());
        let mut s = Solver { child, inp, out, log: log.then(String::new), cmd: cmd.to_string(), base: String::new(), in_check: false, retry: true, deadline: None };
        s.send("(set-option :produce-models true)")?;
        if let Some(l) = logic {
            s.send(&format!("(set-logic {l})"))?;
        }
        if let Some(ms) = quick {
            s.send(&format!("(set-option :timeout {ms})"))?;
            s.retry = false;
            s.deadline = Some(Instant::now() + std::time::Duration::from_millis(ms));
        }
        Ok(s)
    }

    /// Limit each check in the running session, but not in a fresh retry: a long
    /// session can slow z3 down, and then a fresh one answers sooner.
    fn session_timeout(&mut self, ms: u64) -> Result<(), String> {
        self.in_check = true;
        let r = self.send(&format!("(set-option :timeout {ms})"));
        self.in_check = false;
        r
    }

    fn send(&mut self, s: &str) -> Result<(), String> {
        if !self.in_check {
            self.base.push_str(s);
            self.base.push('\n');
        }
        if let Some(l) = self.log.as_mut() {
            l.push_str(s);
            l.push('\n');
        }
        writeln!(self.inp, "{s}").map_err(|e| format!("SMT solver stopped: {e}"))
    }

    fn line(&mut self) -> Result<String, String> {
        let mut l = String::new();
        loop {
            l.clear();
            let n = self.out.read_line(&mut l).map_err(|e| e.to_string())?;
            if n == 0 {
                return Err("SMT solver stopped unexpectedly".into());
            }
            if !l.trim().is_empty() {
                return Ok(l.trim().to_string());
            }
        }
    }

    /// Is `goal` true whenever all `hyps` are? On a counterexample, the values of `show`.
    fn check(&mut self, hyps: &[String], goal: &str, show: &[String]) -> Result<Answer, String> {
        if self.deadline.is_some_and(|d| Instant::now() >= d) {
            return Ok(Answer::Unknown("the solver's short look ran out of time".into()));
        }
        let r = self.check_here(hyps, goal, show)?;
        if let (Answer::Unknown(_), true) = (&r, self.retry) {
            // A long incremental session can slow the solver down; a fresh one with the
            // same facts often answers at once.
            if let Ok(a) = self.check_fresh(hyps, goal, show) {
                if !matches!(a, Answer::Unknown(_)) {
                    return Ok(a);
                }
            }
        }
        Ok(r)
    }

    /// Run one check in new solver processes. With z3, two configurations race (the
    /// default and one with E-matching off, which often does better on the array
    /// method's quantifiers); the first definite answer wins.
    fn check_fresh(&mut self, hyps: &[String], goal: &str, show: &[String]) -> Result<Answer, String> {
        let parts: Vec<String> = self.cmd.split_whitespace().map(String::from).collect();
        if parts.is_empty() {
            return Err("empty --solver command".into());
        }
        let mut script = self.base.clone();
        for h in hyps {
            script.push_str(&format!("(assert {h})\n"));
        }
        script.push_str(&format!("(assert (not {goal}))\n(check-sat)\n"));
        if !show.is_empty() {
            script.push_str(&format!("(get-value ({}))\n", show.join(" ")));
        }
        script.push_str("(exit)\n");
        let mut cmds = vec![parts.clone()];
        if parts[0].ends_with("z3") {
            let mut alt = parts.clone();
            alt.push("smt.ematching=false".into());
            cmds.push(alt);
        }
        let (tx, rx) = std::sync::mpsc::channel();
        let mut pids = Vec::new();
        for c in cmds.iter() {
            let mut child = match Command::new(&c[0]).args(&c[1..]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn() {
                Ok(ch) => ch,
                Err(e) => return Err(e.to_string()),
            };
            pids.push(child.id());
            let script = script.clone();
            let tx = tx.clone();
            std::thread::spawn(move || {
                if let Some(mut inp) = child.stdin.take() {
                    let _ = inp.write_all(script.as_bytes());
                }
                let out = child.wait_with_output().map(|o| String::from_utf8_lossy(&o.stdout).to_string()).unwrap_or_default();
                let _ = tx.send(out);
            });
        }
        drop(tx);
        let mut answer = Answer::Unknown("the solver gave up (unknown)".into());
        for text in rx.iter() {
            let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
            match lines.next() {
                Some("unsat") => answer = Answer::Valid,
                Some("sat") => answer = Answer::Counter(if show.is_empty() { Vec::new() } else { parse_values(&lines.collect::<Vec<_>>().join(" ")) }),
                _ => continue,
            }
            break;
        }
        // Stop the other configuration if it is still running.
        for pid in pids {
            let _ = Command::new("kill").arg(pid.to_string()).stderr(Stdio::null()).status();
        }
        Ok(answer)
    }

    fn check_here(&mut self, hyps: &[String], goal: &str, show: &[String]) -> Result<Answer, String> {
        self.in_check = true;
        self.send("(push 1)")?;
        for h in hyps {
            self.send(&format!("(assert {h})"))?;
        }
        self.send(&format!("(assert (not {goal}))"))?;
        self.send("(check-sat)")?;
        self.inp.flush().map_err(|e| e.to_string())?;
        let ans = self.line()?;
        let r = match ans.as_str() {
            "unsat" => Answer::Valid,
            "sat" => {
                let mut vals = Vec::new();
                if !show.is_empty() {
                    self.send(&format!("(get-value ({}))", show.join(" ")))?;
                    self.inp.flush().map_err(|e| e.to_string())?;
                    let mut text = String::new();
                    let mut depth = 0i32;
                    loop {
                        let l = self.line()?;
                        depth += l.matches('(').count() as i32 - l.matches(')').count() as i32;
                        text.push_str(&l);
                        text.push(' ');
                        if depth <= 0 {
                            break;
                        }
                    }
                    vals = parse_values(&text);
                }
                Answer::Counter(vals)
            }
            "unknown" | "timeout" => Answer::Unknown("the solver gave up (unknown)".into()),
            other => return Err(format!("unexpected answer from the SMT solver: {other}")),
        };
        self.send("(pop 1)")?;
        self.in_check = false;
        Ok(r)
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        let _ = writeln!(self.inp, "(exit)");
        let _ = self.inp.flush();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Values from `((a #x05) (b (_ bv7 8)) (c #b0101))`, in order.
fn parse_values(text: &str) -> Vec<i128> {
    // The answer is `((term value) (term value) ...)`. Terms can hold literals too
    // (`(select T (bvadd p (_ bv1 28)))`), so only the second item of each pair counts.
    let toks: Vec<String> = text.replace('(', " ( ").replace(')', " ) ").split_whitespace().map(String::from).collect();
    // Skip one s-expression starting at i; returns the index after it.
    fn skip(toks: &[String], mut i: usize) -> usize {
        if toks.get(i).map(String::as_str) != Some("(") {
            return i + 1;
        }
        let mut depth = 0;
        while i < toks.len() {
            match toks[i].as_str() {
                "(" => depth += 1,
                ")" => {
                    depth -= 1;
                    if depth == 0 {
                        return i + 1;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        i
    }
    fn literal(toks: &[String], i: usize) -> Option<i128> {
        let t = toks.get(i)?;
        if let Some(h) = t.strip_prefix("#x") {
            return i128::from_str_radix(h, 16).ok();
        }
        if let Some(b) = t.strip_prefix("#b") {
            return i128::from_str_radix(b, 2).ok();
        }
        if t == "(" && toks.get(i + 1).map(String::as_str) == Some("_") {
            return toks.get(i + 2)?.strip_prefix("bv")?.parse::<i128>().ok();
        }
        None
    }
    let mut out = Vec::new();
    let Some(mut i) = toks.iter().position(|t| t == "(") else { return out };
    i += 1;
    while i < toks.len() && toks[i] == "(" {
        let v = skip(&toks, i + 1); // past the term
        out.push(literal(&toks, v).unwrap_or(0));
        i = skip(&toks, i);
    }
    out
}

#[derive(Clone)]
struct St {
    cells: BTreeMap<i64, String>,
    ptr: i64,
    marks: HashMap<String, i64>,
}

enum Stop {
    Fail { msg: String, at: Option<Pos>, inputs: Vec<Value>, state: Vec<Value> },
    Unknown { msg: String, at: Option<Pos> },
}

fn unknown(msg: impl Into<String>, at: Pos) -> Stop {
    Stop::Unknown { msg: msg.into(), at: Some(at) }
}

struct Smt<'a> {
    s: &'a Setup<'a>,
    sv: Solver,
    cw: u32,
    ew: u32,
    max: u64,
    wrap: bool,
    n: usize,
    hyps: Vec<String>,
    /// old(...) values of the open contracts, innermost last.
    olds: Vec<Vec<String>>,
    /// Cells of open nested contracts that must not change: (offset, value at requires).
    keeps: Vec<Vec<(i64, String)>>,
    p0: String,
    inputs: Vec<(String, String)>,
    vcs: usize,
    /// Inner contracts used as summaries.
    used: Vec<Pos>,
}

/// The solver, then a check of its counterexample: with loop invariants and inner
/// contracts it works from what they say, so when they say too little it can come
/// up with inputs that in fact pass. Those are run, and only a real failure counts.
/// When they pass, other inputs are run to look for a real failure: the cells at the
/// solver's failing point, taken as inputs, and with `search`, every input when they
/// fit in --max-cases.
fn smt_checked(s: &Setup, opt: &Options, o: &mut Outcome, search: bool) {
    smt_any(s, opt, o);
    if o.status != "failed" {
        return;
    }
    let frame_vals = |pick: &dyn Fn(&String) -> Option<i64>| -> Option<Vec<i64>> {
        s.frame.iter().map(|(off, name)| s.pinned.get(off).copied().or_else(|| pick(name))).collect()
    };
    let from_inputs = |name: &String| o.inputs.iter().find(|v| &v.name == name).map(|v| v.value);
    let Some(vals) = frame_vals(&from_inputs) else { return };
    let one = Options { timeout: opt.timeout.max(10.0), ..opt.clone() };
    // Run one input: None when it cannot be run.
    let run_one = |vals: Vec<i64>| -> Option<Outcome> {
        let mut run = Outcome { status: "unknown", ..o.clone() };
        exhaustive_with(s, &one, &mut run, Some(vals)).is_ok().then_some(run)
    };
    let what = o.message.split("; for example").next().unwrap_or("").to_string();
    // What a failing run says, after "first: <inputs>: ".
    let reason = |run: &Outcome| {
        let first = format!("first: {}: ", show(&run.inputs));
        run.message.find(&first).map(|k| run.message[k + first.len()..].to_string()).unwrap_or(run.message.clone())
    };
    // When the code really fails, advice on what to add to the invariant is beside the point.
    let plain = what.split("; add ").next().unwrap_or("").to_string();
    match run_one(vals.clone()) {
        // It cannot be run: the solver's report stands.
        None => return,
        Some(run) if run.status == "failed" => {
            o.message = format!("{plain}; for example with inputs {}, which fails when run: {}", show(&o.inputs), reason(&run));
            return;
        }
        Some(_) => {}
    }
    let example = show(&o.inputs);
    // The cells where the solver's condition fails, as inputs: for a loop at the start
    // of the contract these are often a real failing input.
    let from_state = |name: &String| o.state.iter().find(|v| &v.name == name).map(|v| v.value).or_else(|| from_inputs(name));
    let mut found: Option<Outcome> = None;
    if let Some(v2) = frame_vals(&from_state).filter(|v2| *v2 != vals) {
        found = run_one(v2).filter(|r| r.status == "failed");
    }
    let mut all_pass = false;
    if found.is_none() && search && input_count(s).is_some_and(|n| n <= opt.max_cases as u128) {
        let mut run = Outcome { status: "unknown", inputs: Vec::new(), state: Vec::new(), ..o.clone() };
        if exhaustive(s, opt, &mut run).is_ok() {
            match run.status {
                "failed" => found = Some(run),
                "proved" => all_pass = true,
                _ => {}
            }
        }
    }
    if let Some(run) = found {
        let (what, why) = (&plain, reason(&run));
        o.status = "failed";
        o.message = match run.failing_cases.filter(|_| run.cases.is_some_and(|c| c > 1)) {
            Some(n) => format!(
                "{what}; running every input, {} of {} fail; first: {}: {why}",
                group(n as u128),
                group(run.cases.unwrap_or(0) as u128),
                show(&run.inputs)
            ),
            None => format!("{what}; for example with inputs {}, which fails when run: {why}", show(&run.inputs)),
        };
        o.at = run.at;
        o.inputs = run.inputs;
        o.state.clear();
        o.failing_cases = run.failing_cases.filter(|_| run.cases.is_some_and(|c| c > 1));
        return;
    }
    o.status = "unknown";
    o.message = if all_pass {
        format!("{what}, going by the loop invariants and inner contracts alone; but every input passes when run, so they say too little to prove it")
    } else {
        format!(
            "{what}, going by the loop invariants and inner contracts alone; but the solver's example ({example}) passes when run, so they may say too little to prove it, or another input may fail"
        )
    };
    o.inputs.clear();
    o.state.clear();
}

/// The offset method first; when it cannot follow the code, the array method.
fn smt_any(s: &Setup, opt: &Options, o: &mut Outcome) {
    // Ranges whose ends depend on the input are only known to the array method.
    if !s.spans.is_empty() || !s.mod_spans.is_empty() {
        arr::smt_arr(s, opt, o);
        return;
    }
    smt(s, opt, o);
    if o.status != "unknown" || o.message.starts_with("cannot start the SMT solver") {
        return;
    }
    o.at = None;
    o.conditions = None;
    o.uses.clear();
    o.inputs.clear();
    o.state.clear();
    arr::smt_arr(s, opt, o);
}

fn smt(s: &Setup, opt: &Options, o: &mut Outcome) {
    o.method = "smt";
    let sv = match Solver::start(&opt.solver, opt.emit.is_some(), Some("QF_BV"), opt.quick) {
        // When this method gives up, the array method tries next; no retry here.
        Ok(mut sv) => {
            sv.retry = false;
            sv
        }
        Err(e) => {
            o.message = e;
            return;
        }
    };
    let cw = s.cfg.cells;
    let ew = match expr_width(s) {
        Some(w) => w,
        None => {
            o.message = "values in the conditions may grow beyond 62 bits, which prove does not handle".into();
            return;
        }
    };
    let mut z = Smt {
        s,
        sv,
        cw,
        ew,
        max: s.cfg.mask() as u64,
        wrap: s.cfg.overflow == Overflow::Wrap,
        n: 0,
        hyps: Vec::new(),
        olds: Vec::new(),
        keeps: Vec::new(),
        p0: String::new(),
        inputs: Vec::new(),
        vcs: 0,
        used: Vec::new(),
    };
    let r = z.run();
    if let (Some(dir), Some(log)) = (&opt.emit, z.sv.log.as_ref()) {
        let _ = std::fs::create_dir_all(dir);
        let stem = std::path::Path::new(&s.p.name).file_stem().map(|x| x.to_string_lossy().to_string()).unwrap_or_default();
        let f = dir.join(format!("{stem}-{}-{}.smt2", s.req.pos.line, s.req.pos.col));
        let _ = std::fs::write(f, log);
    }
    o.conditions = Some(z.vcs);
    o.uses = z.used.clone();
    match r {
        Ok(()) => {
            o.status = "proved";
            o.message = format!("an SMT solver showed all {} conditions for every input", z.vcs);
            if !z.used.is_empty() {
                let at: Vec<String> = z.used.iter().map(|p| format!("{}:{}", p.line, p.col)).collect();
                let many = at.len() > 1;
                o.message += &format!(
                    ", using the contract{} at {} for the code {}",
                    if many { "s" } else { "" },
                    at.join(", "),
                    if many { "they cover" } else { "it covers" }
                );
            }
        }
        Err(Stop::Fail { msg, at, inputs, state }) => {
            o.status = "failed";
            o.message = if inputs.is_empty() { msg } else { format!("{msg}; for example with inputs {}", show(&inputs)) };
            o.at = at;
            o.inputs = inputs;
            o.state = state;
        }
        Err(Stop::Unknown { msg, at }) => {
            o.message = msg;
            o.at = at;
        }
    }
}

/// Bit width for condition arithmetic: wide enough that nothing overflows.
fn expr_width(s: &Setup) -> Option<u32> {
    let max = s.cfg.mask() as u128;
    let pos = s.cfg.tape_limit as u128 + 65536;
    let mut olds_bound = 0u128;
    let mut all: Vec<&Expr> = Vec::new();
    for i in s.c.start..=s.c.end {
        if let OpKind::Assert(a) = s.p.ops[i].kind {
            let ann = &s.p.annots[a as usize];
            for c in &ann.conds {
                match &c.lhs {
                    Lhs::Expr(e) => all.push(e),
                    Lhs::Span(a, b) => {
                        all.push(a);
                        all.push(b);
                    }
                    Lhs::Range(..) => {}
                }
                all.push(&c.rhs);
            }
            all.extend(ann.decreases.iter());
            all.extend(ann.marks.iter().filter_map(|(_, e)| e.as_ref()));
            for e in &ann.olds {
                olds_bound = olds_bound.max(bound(e, max, pos, 0));
            }
        }
    }
    let b = all.iter().map(|e| bound(e, max, pos, olds_bound)).max().unwrap_or(0).max(max).max(pos);
    let bits = 128 - b.leading_zeros() + 2;
    (bits <= 64).then_some(bits.max(s.cfg.cells + 2))
}

fn bound(e: &Expr, max: u128, pos: u128, olds: u128) -> u128 {
    match e {
        Expr::Int(v) => v.unsigned_abs() as u128,
        Expr::Ptr => pos,
        Expr::Cell | Expr::At(_) => max,
        Expr::Name(_) => max.max(pos),
        Expr::Steps | Expr::Out | Expr::Read | Expr::Last => u64::MAX as u128,
        Expr::OldRef(_) => olds,
        Expr::Pos(_) | Expr::Next0(_) | Expr::Prev0(_) => pos,
        Expr::AtPos(_) => max,
        Expr::Old(x) | Expr::Neg(x) => bound(x, max, pos, olds),
        Expr::Bin(op, a, b) => {
            let (x, y) = (bound(a, max, pos, olds), bound(b, max, pos, olds));
            match op {
                BinOp::Add | BinOp::Sub => x.saturating_add(y),
                BinOp::Mul => x.saturating_mul(y),
                BinOp::Div => x,
                BinOp::Mod => y,
            }
        }
        Expr::Cmp(..) => 1,
        Expr::Ite(_, a, b) => bound(a, max, pos, olds).max(bound(b, max, pos, olds)),
    }
}

fn bv(v: i128, w: u32) -> String {
    let m: u128 = if w >= 128 { u128::MAX } else { (1u128 << w) - 1 };
    format!("(_ bv{} {w})", (v as u128) & m)
}

fn smt_cmp(op: CmpOp, a: &str, b: &str) -> String {
    match op {
        CmpOp::Eq => format!("(= {a} {b})"),
        CmpOp::Ne => format!("(distinct {a} {b})"),
        CmpOp::Lt => format!("(bvslt {a} {b})"),
        CmpOp::Le => format!("(bvsle {a} {b})"),
        CmpOp::Gt => format!("(bvsgt {a} {b})"),
        CmpOp::Ge => format!("(bvsge {a} {b})"),
    }
}

impl<'a> Smt<'a> {
    fn csort(&self) -> String {
        format!("(_ BitVec {})", self.cw)
    }
    fn esort(&self) -> String {
        format!("(_ BitVec {})", self.ew)
    }

    fn io(&self, e: String) -> Stop {
        Stop::Unknown { msg: e, at: None }
    }

    fn fresh(&mut self, prefix: &str, sort: &str) -> Result<String, Stop> {
        self.n += 1;
        let name = format!("{prefix}{}", self.n);
        self.sv.send(&format!("(declare-const {name} {sort})")).map_err(|e| self.io(e))?;
        Ok(name)
    }

    fn def(&mut self, term: String, sort: &str) -> Result<String, Stop> {
        if !term.starts_with('(') {
            return Ok(term);
        }
        self.n += 1;
        let name = format!("t{}", self.n);
        self.sv.send(&format!("(define-fun {name} () {sort} {term})")).map_err(|e| self.io(e))?;
        Ok(name)
    }

    fn zext(&self, t: &str) -> String {
        format!("((_ zero_extend {}) {t})", self.ew - self.cw)
    }

    /// Show that `goal` holds; otherwise stop with `what` and a counterexample.
    fn vc(&mut self, goal: &str, what: impl Into<String>, at: Pos, st: &St) -> Result<(), Stop> {
        let mut terms: Vec<String> = self.inputs.iter().map(|(_, t)| t.clone()).collect();
        let cells: Vec<(i64, String)> = st.cells.iter().map(|(k, v)| (*k, v.clone())).collect();
        terms.extend(cells.iter().map(|(_, t)| t.clone()));
        match self.sv.check(&self.hyps, goal, &terms).map_err(|e| self.io(e))? {
            Answer::Valid => {
                self.vcs += 1;
                Ok(())
            }
            Answer::Counter(v) => {
                let n = self.inputs.len();
                let signed = |x: i128| x as i64;
                let inputs: Vec<Value> =
                    self.inputs.iter().zip(&v).map(|((name, _), x)| Value { name: name.clone(), value: signed(*x) }).collect();
                let mut state = Vec::new();
                let mut differs = false;
                for (k, ((off, _), x)) in cells.iter().zip(v.iter().skip(n)).enumerate() {
                    let name = self.s.frame.get(off).cloned().unwrap_or_else(|| self.s.label(*off));
                    if inputs.get(k).map(|i| i.value) != Some(signed(*x)) {
                        differs = true;
                    }
                    state.push(Value { name, value: signed(*x) });
                }
                if !differs {
                    state.clear();
                }
                // Leave out cells the requires fixes to one value, where they still hold it.
                let offs: Vec<i64> = self.s.frame.keys().copied().collect();
                let fixed = |k: usize, v: i64| offs.get(k).and_then(|o| self.s.pinned.get(o)) == Some(&v);
                let inputs: Vec<Value> = inputs.into_iter().enumerate().filter(|(k, x)| !fixed(*k, x.value)).map(|(_, x)| x).collect();
                let same = |k: usize| self.inputs.get(k).map(|(_, t)| t) == cells.get(k).map(|(_, t)| t);
                let state: Vec<Value> =
                    state.into_iter().enumerate().filter(|(k, x)| !(fixed(*k, x.value) && same(*k))).map(|(_, x)| x).collect();
                Err(Stop::Fail { msg: what.into(), at: Some(at), inputs, state })
            }
            Answer::Unknown(m) => Err(Stop::Unknown { msg: format!("{}: {m}", what.into()), at: Some(at) }),
        }
    }

    fn cell(&self, st: &St, off: i64, at: Pos, what: &str) -> Result<String, Stop> {
        match st.cells.get(&off) {
            Some(t) => Ok(t.clone()),
            None => Err(Stop::Fail {
                msg: format!("{what} {}, which the contract does not name (add it to the requires, or to modifies)", self.s.label(off)),
                at: Some(at),
                inputs: Vec::new(),
                state: Vec::new(),
            }),
        }
    }

    fn addr(&self, a: &Addr, st: &St, at: Pos) -> Result<i64, Stop> {
        resolve(a, self.s.abs, &st.marks, &self.s.names, Some(st.ptr)).map_err(|m| unknown(m, at))
    }

    fn position(&self, e: &Expr, st: &St, at: Pos) -> Result<i64, Stop> {
        let mut s2 = Setup { marks: st.marks.clone(), ..self.s.shallow() };
        s2.abs = self.s.abs;
        s2.position(e, st.ptr).map_err(|m| unknown(m, at))
    }

    fn term(&mut self, e: &Expr, st: &St, at: Pos) -> Result<String, Stop> {
        let w = self.ew;
        Ok(match e {
            Expr::Int(v) => bv(*v as i128, w),
            Expr::Ptr => format!("(bvadd {} {})", self.p0, bv(st.ptr as i128, w)),
            Expr::Cell => {
                let c = self.cell(st, st.ptr, at, "an annotation reads")?;
                self.zext(&c)
            }
            Expr::At(a) => {
                let off = self.addr(a, st, at)?;
                let c = self.cell(st, off, at, "an annotation reads")?;
                self.zext(&c)
            }
            Expr::Name(n) => {
                if let Some(a) = self.s.names.get(n).cloned() {
                    let off = self.addr(&a, st, at)?;
                    let c = self.cell(st, off, at, "an annotation reads")?;
                    self.zext(&c)
                } else if let Some(o) = st.marks.get(n) {
                    format!("(bvadd {} {})", self.p0, bv(*o as i128, w))
                } else {
                    return Err(unknown(format!("`{n}` is not known here"), at));
                }
            }
            Expr::Neg(x) => format!("(bvneg {})", self.term(x, st, at)?),
            Expr::Bin(op, a, b) => {
                let pow2 = |m: i64| m > 0 && (m as u64).is_power_of_two() && (m as u64).trailing_zeros() < self.ew;
                if *op == BinOp::Mod && b.constant().is_some_and(pow2) {
                    let k = (b.constant().unwrap() as u64).trailing_zeros();
                    if k == 0 {
                        return Ok(bv(0, w));
                    }
                    let low = self.term_low(a, k, st, at)?;
                    let low = self.def(low, &format!("(_ BitVec {k})"))?;
                    return Ok(format!("((_ zero_extend {}) {low})", w - k));
                }
                let (x, y) = (self.term(a, st, at)?, self.term(b, st, at)?);
                match op {
                    BinOp::Add => format!("(bvadd {x} {y})"),
                    BinOp::Sub => format!("(bvsub {x} {y})"),
                    BinOp::Mul => format!("(bvmul {x} {y})"),
                    BinOp::Div | BinOp::Mod => {
                        let es = self.esort();
                        let x = self.def(x, &es)?;
                        let y = self.def(y, &es)?;
                        let z = bv(0, w);
                        self.vc(&format!("(distinct {y} {z})"), format!("{} by zero", if *op == BinOp::Div { "division" } else { "modulo" }), at, st)?;
                        let q = self.def(format!("(bvsdiv {x} {y})"), &es)?;
                        let r = self.def(format!("(bvsrem {x} {y})"), &es)?;
                        let one = bv(1, w);
                        // Euclidean, like the evaluator: the remainder is never negative.
                        let neg = format!("(bvslt {r} {z})");
                        let pos = format!("(bvsgt {y} {z})");
                        if *op == BinOp::Div {
                            format!("(ite {neg} (ite {pos} (bvsub {q} {one}) (bvadd {q} {one})) {q})")
                        } else {
                            format!("(ite {neg} (ite {pos} (bvadd {r} {y}) (bvsub {r} {y})) {r})")
                        }
                    }
                }
            }
            Expr::Cmp(op, a, b) => {
                let (x, y) = (self.term(a, st, at)?, self.term(b, st, at)?);
                format!("(ite {} {} {})", smt_cmp(*op, &x, &y), bv(1, w), bv(0, w))
            }
            Expr::Ite(c, a, b) => {
                let t = self.test(c, st, at)?;
                let (x, y) = (self.term(a, st, at)?, self.term(b, st, at)?);
                format!("(ite {t} {x} {y})")
            }
            Expr::OldRef(k) => match self.olds.last().and_then(|o| o.get(*k as usize)) {
                Some(t) => t.clone(),
                None => return Err(unknown("old(...) has no saved value here", at)),
            },
            Expr::Old(_) => return Err(unknown("old(...) is only allowed inside a contract", at)),
            Expr::Pos(a) => {
                let off = self.addr(a, st, at)?;
                format!("(bvadd {} {})", self.p0, bv(off as i128, w))
            }
            Expr::Next0(_) | Expr::Prev0(_) => return Err(unknown("next0 and prev0 need the array method", at)),
            Expr::AtPos(x) => {
                let off = self.position(x, st, at)?;
                let c = self.cell(st, off, at, "an annotation reads")?;
                self.zext(&c)
            }
            Expr::Steps | Expr::Out | Expr::Read | Expr::Last => {
                return Err(unknown("prove --method smt cannot reason about steps, out, read or last; use --method exhaustive", at))
            }
        })
    }

    /// The low `k` bits of an expression. Sums, differences and products only need the
    /// low bits of their parts, so they are computed at width k.
    fn term_low(&mut self, e: &Expr, k: u32, st: &St, at: Pos) -> Result<String, Stop> {
        let low = |t: String, from: u32| -> String {
            if from == k {
                t
            } else if from > k {
                format!("((_ extract {} 0) {t})", k - 1)
            } else {
                format!("((_ zero_extend {}) {t})", k - from)
            }
        };
        Ok(match e {
            Expr::Int(v) => bv(*v as i128, k),
            Expr::Neg(x) => format!("(bvneg {})", self.term_low(x, k, st, at)?),
            Expr::Bin(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), a, b) => {
                let (x, y) = (self.term_low(a, k, st, at)?, self.term_low(b, k, st, at)?);
                let f = match op {
                    BinOp::Add => "bvadd",
                    BinOp::Sub => "bvsub",
                    _ => "bvmul",
                };
                format!("({f} {x} {y})")
            }
            Expr::Cell | Expr::At(_) | Expr::Name(_) => {
                let t = self.term(e, st, at)?;
                // A cell is a zero-extended cell-width value: take it directly.
                match t.strip_prefix(&format!("((_ zero_extend {}) ", self.ew - self.cw)).and_then(|r| r.strip_suffix(')')) {
                    Some(c) => low(c.to_string(), self.cw),
                    None => low(t, self.ew),
                }
            }
            _ => {
                let t = self.term(e, st, at)?;
                low(t, self.ew)
            }
        })
    }

    /// An expression as an SMT boolean: true when it is non-zero.
    fn test(&mut self, e: &Expr, st: &St, at: Pos) -> Result<String, Stop> {
        Ok(match e {
            Expr::Int(v) => (if *v != 0 { "true" } else { "false" }).into(),
            Expr::Cmp(op, a, b) => {
                let (x, y) = (self.term(a, st, at)?, self.term(b, st, at)?);
                smt_cmp(*op, &x, &y)
            }
            Expr::Ite(c, a, b) => format!("(ite {} {} {})", self.test(c, st, at)?, self.test(a, st, at)?, self.test(b, st, at)?),
            _ => {
                let t = self.term(e, st, at)?;
                format!("(not (= {t} {}))", bv(0, self.ew))
            }
        })
    }

    fn cond(&mut self, c: &Cond, st: &St, at: Pos) -> Result<String, Stop> {
        if let (Lhs::Expr(e @ Expr::Ite(..)), CmpOp::Ne, Expr::Int(0)) = (&c.lhs, c.op, &c.rhs) {
            return self.test(e, st, at);
        }
        let r = self.term(&c.rhs, st, at)?;
        let r = self.def(r, &self.esort())?;
        match &c.lhs {
            Lhs::Expr(e) => {
                let l = self.term(e, st, at)?;
                Ok(smt_cmp(c.op, &l, &r))
            }
            Lhs::Range(..) | Lhs::Span(..) => {
                let (x, y) = match &c.lhs {
                    Lhs::Range(a, b) => (self.addr(a, st, at)?, self.addr(b, st, at)?),
                    Lhs::Span(a, b) => {
                        // Ends known from the pointer and marks; anything else needs the array method.
                        let end = |z: &Self, e: &Expr| match e {
                            Expr::Pos(a) => z.addr(a, st, at),
                            e => z.position(e, st, at),
                        };
                        (end(self, a)?, end(self, b)?)
                    }
                    Lhs::Expr(_) => unreachable!(),
                };
                if y < x {
                    return Ok("true".into());
                }
                if y - x > 4096 {
                    return Err(unknown(format!("`{}`: the range is too large", c.text), at));
                }
                let mut parts = Vec::new();
                for i in x..=y {
                    let t = self.cell(st, i, at, "an annotation reads")?;
                    parts.push(smt_cmp(c.op, &self.zext(&t), &r));
                }
                Ok(if parts.len() == 1 { parts.pop().unwrap() } else { format!("(and {})", parts.join(" ")) })
            }
        }
    }

    fn set_marks(&self, ann: &Annotation, st: &mut St) -> Result<(), Stop> {
        for (n, e) in &ann.marks {
            let off = match e {
                None => st.ptr,
                Some(e) => self.position(e, st, ann.pos)?,
            };
            st.marks.insert(n.clone(), off);
        }
        Ok(())
    }

    fn run(&mut self) -> Result<(), Stop> {
        let s = self.s;
        let mut st = St { cells: BTreeMap::new(), ptr: 0, marks: s.marks.clone() };
        let cs = self.csort();
        let es = self.esort();
        for (off, label) in &s.frame {
            let t = self.fresh("i", &cs)?;
            st.cells.insert(*off, t.clone());
            self.inputs.push((label.clone(), t));
        }
        match s.abs {
            Some(p0) => self.p0 = bv(p0 as i128, self.ew),
            None => {
                self.p0 = self.fresh("p", &es)?;
                let lo = s.frame.keys().next().copied().unwrap_or(0).min(0);
                let z = bv(0, self.ew);
                // p0 itself in range too, or p0+lo could pass the top and wrap.
                self.hyps.push(format!("(bvsle {z} {})", self.p0));
                self.hyps.push(format!("(bvsle {z} (bvadd {} {}))", self.p0, bv(lo as i128, self.ew)));
                self.hyps.push(format!("(bvsle {} {})", self.p0, bv(s.cfg.tape_limit as i128, self.ew)));
            }
        }
        // The requires is assumed.
        for c in &s.req.conds {
            let t = self.cond(c, &st, s.req.pos)?;
            self.hyps.push(t);
        }
        let mut olds = Vec::new();
        for e in &s.req.olds {
            let t = self.term(e, &st, s.req.pos)?;
            olds.push(self.def(t, &es)?);
        }
        self.olds.push(olds);
        let start: BTreeMap<i64, String> = st.cells.clone();
        self.exec(s.c.start + 1, s.c.end, &mut st)?;
        let at = s.ens.pos;
        for c in &s.ens.conds {
            let g = self.cond(c, &st, at)?;
            self.vc(&g, format!("the ensures may fail: `{}`", c.text), at, &st)?;
        }
        if let Some(m) = &s.modifies {
            for (off, label) in &s.frame {
                if !m.contains(off) {
                    let g = format!("(= {} {})", st.cells[off], start[off]);
                    self.vc(&g, format!("{label} may change, but the contract does not list it in modifies"), at, &st)?;
                }
            }
        }
        Ok(())
    }

    fn exec(&mut self, from: usize, to: usize, st: &mut St) -> Result<(), Stop> {
        let p = self.s.p;
        let mut i = from;
        while i < to {
            let op = p.ops[i];
            match op.kind {
                OpKind::Cmd(Cmd::Inc | Cmd::Dec) => {
                    // A run of + and - on one cell.
                    let mut j = i;
                    let (mut d, mut hi, mut lo) = (0i64, 0i64, 0i64);
                    let mut checked = !self.wrap;
                    while j < to {
                        match p.ops[j].kind {
                            OpKind::Cmd(Cmd::Inc) => d += 1,
                            OpKind::Cmd(Cmd::Dec) => d -= 1,
                            _ => break,
                        }
                        checked |= p.is_checked(j);
                        hi = hi.max(d);
                        lo = lo.min(d);
                        j += 1;
                    }
                    let c = self.cell(st, st.ptr, op.pos, "changes")?;
                    if checked {
                        let mut parts = Vec::new();
                        if hi > 0 {
                            parts.push(format!("(bvule {c} {})", bv((self.max as i64 - hi).max(-1) as i128, self.cw)));
                            if hi as u64 > self.max {
                                parts.push("false".into());
                            }
                        }
                        if lo < 0 {
                            parts.push(format!("(bvuge {c} {})", bv(-lo as i128, self.cw)));
                            if (-lo) as u64 > self.max {
                                parts.push("false".into());
                            }
                        }
                        if !parts.is_empty() {
                            let g = format!("(and true {})", parts.join(" "));
                            self.vc(&g, "a cell may overflow or underflow here (wrapping is off)", op.pos, st)?;
                        }
                    }
                    let cs = self.csort();
                    let t = self.def(format!("(bvadd {c} {})", bv(d as i128, self.cw)), &cs)?;
                    st.cells.insert(st.ptr, t);
                    i = j;
                    continue;
                }
                OpKind::Cmd(Cmd::Left) => st.ptr -= 1,
                OpKind::Cmd(Cmd::Right) => st.ptr += 1,
                OpKind::Cmd(Cmd::Out) => {
                    self.cell(st, st.ptr, op.pos, "outputs")?;
                }
                OpKind::Cmd(Cmd::In) => return Err(unknown("prove does not support `,` yet", op.pos)),
                OpKind::Marker => {}
                OpKind::Assert(a) if p.annots[a as usize].kind == AnnKind::Requires => {
                    // An inner contract: use it instead of the code it covers.
                    let ci = p.contracts.iter().position(|c| c.requires == a).ok_or_else(|| unknown("unmatched {requires}", op.pos))?;
                    self.call(ci, st)?;
                    i = p.contracts[ci].end + 1;
                    continue;
                }
                OpKind::Assert(a) => self.annotation(&p.annots[a as usize], st)?,
                OpKind::Cmd(Cmd::Open) => {
                    self.exec_loop(i, st)?;
                    i = p.jump[i] as usize + 1;
                    continue;
                }
                OpKind::Cmd(Cmd::Close) => return Err(unknown("unbalanced `]`", op.pos)),
            }
            i += 1;
        }
        Ok(())
    }

    fn annotation(&mut self, ann: &Annotation, st: &mut St) -> Result<(), Stop> {
        let at = ann.pos;
        match ann.kind {
            AnnKind::Assert | AnnKind::Invariant => {
                for c in &ann.conds {
                    let g = self.cond(c, st, at)?;
                    self.vc(&g, format!("the assertion may fail: `{}`", c.text), at, st)?;
                    self.hyps.push(g);
                }
                self.set_marks(ann, st)
            }
            AnnKind::Requires => {
                // A contract inside this one: its requires must hold here.
                self.set_marks(ann, st)?;
                for c in &ann.conds {
                    let g = self.cond(c, st, at)?;
                    self.vc(&g, format!("the inner requires may fail: `{}`", c.text), at, st)?;
                    self.hyps.push(g);
                }
                let es = self.esort();
                let mut olds = Vec::new();
                for e in &ann.olds {
                    let t = self.term(e, st, at)?;
                    olds.push(self.def(t, &es)?);
                }
                self.olds.push(olds);
                let mut keep = Vec::new();
                if let Some(mods) = &ann.modifies {
                    let mut may = Vec::new();
                    for (a, b) in mods {
                        may.push((self.addr(a, st, at)?, self.addr(b, st, at)?));
                    }
                    for (a, b) in &ann.keep {
                        let (x, y) = (self.addr(a, st, at)?, self.addr(b, st, at)?);
                        for i in x..=y.min(x + 4096) {
                            if !may.iter().any(|&(a, b)| a <= i && i <= b) && !keep.iter().any(|(j, _)| *j == i) {
                                keep.push((i, self.cell(st, i, at, "the inner contract names")?));
                            }
                        }
                    }
                }
                self.keeps.push(keep);
                Ok(())
            }
            AnnKind::Ensures => {
                for c in &ann.conds {
                    let g = self.cond(c, st, at)?;
                    self.vc(&g, format!("the inner ensures may fail: `{}`", c.text), at, st)?;
                    self.hyps.push(g);
                }
                if let Some(keep) = self.keeps.pop() {
                    for (i, t) in keep {
                        let now = self.cell(st, i, at, "the inner contract names")?;
                        let label = self.s.label(i);
                        self.vc(&format!("(= {now} {t})"), format!("{label} may change, but the inner contract does not list it in modifies"), at, st)?;
                    }
                }
                self.olds.pop();
                self.set_marks(ann, st)
            }
        }
    }

    /// What an inner contract may change, relative to where it starts, and where it
    /// leaves the pointer.
    fn call_shape(&self, ci: usize) -> Result<(Vec<i64>, i64), Stop> {
        let p = self.s.p;
        let c = &p.contracts[ci];
        let req = &p.annots[c.requires as usize];
        let ens = &p.annots[c.ensures as usize];
        let at = req.pos;
        let inner = Setup::new(p, c, &self.s.cfg)
            .map_err(|(m, _)| unknown(format!("the contract at {}:{} cannot be used as a summary: {m}", at.line, at.col), at))?;
        if inner.abs.is_some() {
            return Err(unknown(
                format!("the contract at {}:{} starts at a fixed cell (p=N), so it cannot be used inside a loop; start it at a mark instead", at.line, at.col),
                at,
            ));
        }
        let cells = match &inner.modifies {
            Some(m) => m.iter().copied().collect(),
            None => inner.frame.keys().copied().collect(),
        };
        Ok((cells, self.end_ptr(&inner, ens)?))
    }

    /// Where an inner contract leaves the pointer, from `p=...` in its ensures
    /// (an offset from where it starts).
    fn end_ptr(&self, inner: &Setup, ens: &Annotation) -> Result<i64, Stop> {
        for c in &ens.conds {
            if let (Lhs::Expr(Expr::Ptr), CmpOp::Eq) = (&c.lhs, c.op) {
                if let Ok(o) = inner.position(&c.rhs, 0) {
                    return Ok(o);
                }
            }
        }
        let at = inner.req.pos;
        Err(unknown(
            format!("the contract at {}:{} does not say where the pointer ends; add p=... to its {{ensures}} so other proofs can use it", at.line, at.col),
            ens.pos,
        ))
    }

    /// Use an inner contract in place of its code: its requires must hold here;
    /// afterwards the cells it may change are unknown except for what its ensures
    /// says. (The inner contract is proved on its own.)
    fn call(&mut self, ci: usize, st: &mut St) -> Result<(), Stop> {
        let s = self.s;
        let p = s.p;
        let c = &p.contracts[ci];
        let req = &p.annots[c.requires as usize];
        let ens = &p.annots[c.ensures as usize];
        let at = req.pos;
        let inner = Setup::new(p, c, &s.cfg)
            .map_err(|(m, _)| unknown(format!("the contract at {}:{} cannot be used as a summary: {m}", at.line, at.col), at))?;
        let start = st.ptr;
        let map = |o: i64| -> Result<i64, Stop> {
            match (inner.abs, s.abs) {
                (None, _) => Ok(start + o),
                (Some(n), Some(p0)) => Ok(n + o - p0),
                (Some(_), None) => Err(unknown(
                    format!("the contract at {}:{} starts at a fixed cell (p=N), but this one starts at a mark; start the inner one at a mark too", at.line, at.col),
                    at,
                )),
            }
        };
        let place = format!("the requires of the contract at {}:{}", at.line, at.col);
        self.set_marks(req, st)?;
        for cnd in &req.conds {
            let g = self.cond(cnd, st, at)?;
            self.vc(&g, format!("{place} may fail here: `{}`", cnd.text), at, st)?;
            self.hyps.push(g);
        }
        let es = self.esort();
        let mut olds = Vec::new();
        for e in &req.olds {
            let t = self.term(e, st, at)?;
            olds.push(self.def(t, &es)?);
        }
        let what = format!("the contract at {}:{} names", at.line, at.col);
        for o in inner.frame.keys() {
            self.cell(st, map(*o)?, at, &what)?;
        }
        let changes: Vec<i64> = match &inner.modifies {
            Some(m) => m.iter().copied().collect(),
            None => inner.frame.keys().copied().collect(),
        };
        let cs = self.csort();
        for o in changes {
            let t = self.fresh("s", &cs)?;
            st.cells.insert(map(o)?, t);
        }
        st.ptr = map(self.end_ptr(&inner, ens)?)?;
        // Marks set inside the inner code are not known afterwards.
        for k in c.start + 1..c.end {
            if let OpKind::Assert(a) = p.ops[k].kind {
                for (n, _) in &p.annots[a as usize].marks {
                    if !req.marks.iter().any(|(m, _)| m == n) {
                        st.marks.remove(n);
                    }
                }
            }
        }
        self.set_marks(ens, st)?;
        self.olds.push(olds);
        for cnd in &ens.conds {
            let g = self.cond(cnd, st, ens.pos)?;
            self.hyps.push(g);
        }
        self.olds.pop();
        if !self.used.contains(&at) {
            self.used.push(at);
        }
        Ok(())
    }

    /// Offsets a loop body writes, relative to where it starts. Err if a loop inside
    /// it moves the pointer, or the body itself does.
    fn writes(&self, from: usize, to: usize) -> Result<BTreeSet<i64>, Stop> {
        let p = self.s.p;
        let mut off = 0i64;
        let mut stack: Vec<(i64, Pos)> = Vec::new();
        let mut out = BTreeSet::new();
        let mut i = from;
        while i < to {
            if let OpKind::Assert(a) = p.ops[i].kind {
                if let Some(ci) = p.contracts.iter().position(|c| c.requires == a) {
                    let (cells, end) = self.call_shape(ci)?;
                    out.extend(cells.iter().map(|o| off + o));
                    off += end;
                    i = p.contracts[ci].end + 1;
                    continue;
                }
            }
            match p.ops[i].kind {
                OpKind::Cmd(Cmd::Inc | Cmd::Dec | Cmd::In) => {
                    out.insert(off);
                }
                OpKind::Cmd(Cmd::Left) => off -= 1,
                OpKind::Cmd(Cmd::Right) => off += 1,
                OpKind::Cmd(Cmd::Open) => stack.push((off, p.ops[i].pos)),
                OpKind::Cmd(Cmd::Close) => {
                    let (o, pos) = stack.pop().unwrap();
                    if o != off {
                        return Err(unknown(
                            format!("the loop at {}:{} moves the pointer by {} each pass, which prove --method smt cannot follow; try --method exhaustive", pos.line, pos.col, off - o),
                            pos,
                        ));
                    }
                }
                _ => {}
            }
            i += 1;
        }
        if off != 0 {
            let pos = p.ops[from - 1].pos;
            return Err(unknown(
                format!("the loop at {}:{} moves the pointer by {off} each pass, which prove --method smt cannot follow; try --method exhaustive", pos.line, pos.col),
                pos,
            ));
        }
        Ok(out)
    }

    /// A loop body of only + - < > that ends where it started and changes its own
    /// cell by exactly 1: offset -> change per pass.
    fn mul_pattern(&self, from: usize, to: usize) -> Option<BTreeMap<i64, i64>> {
        let p = self.s.p;
        let mut off = 0;
        let mut d: BTreeMap<i64, i64> = BTreeMap::new();
        for i in from..to {
            match p.ops[i].kind {
                OpKind::Cmd(Cmd::Inc) => *d.entry(off).or_default() += 1,
                OpKind::Cmd(Cmd::Dec) => *d.entry(off).or_default() -= 1,
                OpKind::Cmd(Cmd::Left) => off -= 1,
                OpKind::Cmd(Cmd::Right) => off += 1,
                OpKind::Marker => {}
                _ => return None,
            }
        }
        let d0 = d.get(&0).copied();
        (off == 0 && matches!(d0, Some(-1) | Some(1))).then_some(d)
    }

    fn exec_loop(&mut self, i: usize, st: &mut St) -> Result<(), Stop> {
        let p = self.s.p;
        let j = p.jump[i] as usize;
        let pos = p.ops[i].pos;
        let c0 = self.cell(st, st.ptr, pos, "the loop tests")?;
        if let Some(OpKind::Assert(a)) = p.ops.get(i + 1).map(|o| o.kind) {
            let inv = &p.annots[a as usize];
            if inv.kind == AnnKind::Invariant {
                return self.invariant_loop(i, j, inv, st);
            }
        }
        let checked = !self.wrap || (i..=j).any(|k| p.is_checked(k));
        if let Some(d) = self.mul_pattern(i + 1, j) {
            if !(checked && d[&0] == 1) {
                return self.summary(d, c0, checked, pos, st);
            }
        }
        self.if_loop(i, j, c0, st)
    }

    /// `[->+>++<<]` and friends: every other cell gets (count * change) added.
    fn summary(&mut self, d: BTreeMap<i64, i64>, c0: String, checked: bool, pos: Pos, st: &mut St) -> Result<(), Stop> {
        let cs = self.csort();
        let cw = self.cw;
        let k = if d[&0] == -1 { c0.clone() } else { self.def(format!("(bvneg {c0})"), &cs)? };
        let ww = cw * 2 + 4;
        for (&o, &dv) in &d {
            if o == 0 {
                continue;
            }
            let at = st.ptr + o;
            let v = self.cell(st, at, pos, "the loop changes")?;
            if checked {
                let zx = |t: &str| format!("((_ zero_extend {}) {t})", ww - cw);
                let r = format!("(bvadd {} (bvmul {} {}))", zx(&v), zx(&k), bv(dv as i128, ww));
                let g = format!("(and (bvsge {r} {}) (bvsle {r} {}))", bv(0, ww), bv(self.max as i128, ww));
                self.vc(&g, "a cell may overflow or underflow in this loop (wrapping is off)", pos, st)?;
            }
            let t = self.def(format!("(bvadd {v} (bvmul {k} {}))", bv(dv as i128, cw)), &cs)?;
            st.cells.insert(at, t);
        }
        st.cells.insert(st.ptr, bv(0, cw));
        Ok(())
    }

    /// A loop that runs at most once: one pass always leaves its cell zero.
    fn if_loop(&mut self, i: usize, j: usize, c0: String, st: &mut St) -> Result<(), Stop> {
        let p = self.s.p;
        let pos = p.ops[i].pos;
        self.writes(i + 1, j)?;
        let saved = self.hyps.clone();
        let z = bv(0, self.cw);
        let taken = format!("(distinct {c0} {z})");
        self.hyps.push(taken.clone());
        let mut sb = st.clone();
        self.exec(i + 1, j, &mut sb)?;
        let cb = sb.cells.get(&sb.ptr).cloned().unwrap_or_else(|| z.clone());
        let once = self.sv.check(&self.hyps, &format!("(= {cb} {z})"), &[]).map_err(|e| self.io(e))?;
        // Facts the body added (an inner contract's ensures, say) hold when the loop ran.
        let added: Vec<String> = self.hyps[saved.len() + 1..].iter().map(|h| format!("(=> {taken} {h})")).collect();
        self.hyps = saved;
        self.hyps.extend(added);
        if !matches!(once, Answer::Valid) {
            return Err(unknown(
                format!(
                    "the loop at {}:{} needs an {{invariant ...}} right after its `[`: prove cannot tell how many times it runs",
                    pos.line, pos.col
                ),
                pos,
            ));
        }
        let cs = self.csort();
        let keys: Vec<i64> = st.cells.keys().copied().collect();
        for k in keys {
            let (a, b) = (sb.cells[&k].clone(), st.cells[&k].clone());
            if a != b {
                let t = self.def(format!("(ite {taken} {a} {b})"), &cs)?;
                st.cells.insert(k, t);
            }
        }
        st.marks.retain(|n, v| sb.marks.get(n) == Some(v));
        Ok(())
    }

    fn invariant_loop(&mut self, i: usize, j: usize, inv: &Annotation, st: &mut St) -> Result<(), Stop> {
        let p = self.s.p;
        let pos = p.ops[i].pos;
        let at = inv.pos;
        let w = self.writes(i + 1, j)?;
        let cs = self.csort();
        for o in &w {
            self.cell(st, st.ptr + o, pos, "the loop changes")?;
        }
        // 1. The invariant holds when the loop is reached.
        for c in &inv.conds {
            let g = self.cond(c, st, at)?;
            self.vc(&g, format!("the invariant may not hold when the loop at {}:{} is reached: `{}`", pos.line, pos.col, c.text), at, st)?;
        }
        // 2. One pass from any state where it holds (and the cell is not zero) keeps it.
        let havoc = |z: &mut Self, from: &St, tag: &str| -> Result<St, Stop> {
            let mut s2 = from.clone();
            for o in &w {
                let t = z.fresh(tag, &cs)?;
                s2.cells.insert(from.ptr + o, t);
            }
            Ok(s2)
        };
        let sh = havoc(self, st, "h")?;
        let saved = self.hyps.clone();
        for c in &inv.conds {
            let g = self.cond(c, &sh, at)?;
            self.hyps.push(g);
        }
        let ch = sh.cells[&sh.ptr].clone();
        let z = bv(0, self.cw);
        self.hyps.push(format!("(distinct {ch} {z})"));
        let dh = match &inv.decreases {
            Some(e) => {
                let t = self.term(e, &sh, at)?;
                Some(self.def(t, &self.esort())?)
            }
            None => None,
        };
        let mut sb = sh.clone();
        self.exec(i + 2, j, &mut sb)?;
        for c in &inv.conds {
            let g = self.cond(c, &sb, at)?;
            self.vc(&g, format!("one pass of the loop at {}:{} may break the invariant `{}`", pos.line, pos.col, c.text), at, &sh)?;
        }
        // 3. Termination: something goes down on every pass.
        match (&inv.decreases, dh) {
            (Some(e), Some(dh)) => {
                let db = self.term(e, &sb, at)?;
                let zero = bv(0, self.ew);
                let g = format!("(and (bvsle {zero} {dh}) (bvslt {db} {dh}))");
                self.vc(&g, format!("`decreases` may not go down on every pass of the loop at {}:{} (or may be negative)", pos.line, pos.col), at, &sh)?;
            }
            _ => {
                let cb = sb.cells[&sb.ptr].clone();
                self.vc(
                    &format!("(bvult {cb} {ch})"),
                    format!(
                        "the loop at {}:{} may not finish: its cell does not go down on every pass; add `decreases ...` to the invariant",
                        pos.line, pos.col
                    ),
                    at,
                    &sh,
                )?;
            }
        }
        self.hyps = saved;
        // 4. After the loop: the invariant holds and the cell is zero.
        let sx = havoc(self, st, "x")?;
        for c in &inv.conds {
            let g = self.cond(c, &sx, at)?;
            self.hyps.push(g);
        }
        let cx = sx.cells[&sx.ptr].clone();
        self.hyps.push(format!("(= {cx} {z})"));
        st.cells = sx.cells;
        Ok(())
    }
}

impl<'a> Setup<'a> {
    /// A copy that shares the program (for position lookups with other marks).
    fn shallow(&self) -> Setup<'a> {
        Setup {
            p: self.p,
            c: self.c,
            req: self.req,
            ens: self.ens,
            cfg: self.cfg.clone(),
            abs: self.abs,
            marks: HashMap::new(),
            preset: Vec::new(),
            names: self.names.clone(),
            frame: BTreeMap::new(),
            modifies: None,
            pinned: HashMap::new(),
            bounds: HashMap::new(),
            spans: Vec::new(),
            mod_spans: Vec::new(),
        }
    }
}
