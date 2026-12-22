//! Machine state and semantics shared by the fast and the step interpreter.

use crate::source::{AnnKind, Addr, Annotation, Base, Cond, Expr, Lhs};
use serde::Serialize;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// A small, fast hasher for the short names used in annotations (the default
/// SipHash showed up as a third of the run time of annotated hot loops).
#[derive(Default, Clone, Copy)]
pub struct FxHasher(u64);

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ b as u64).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
        }
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

pub type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

/// Positions recorded by `{mark NAME}`. Each name gets a slot number once, so that
/// compiled annotations can read and set marks without hashing.
#[derive(Default, Clone, Debug)]
pub struct Marks {
    index: FxMap<String, u32>,
    names: Vec<String>,
    vals: Vec<Option<i64>>,
}

impl Marks {
    /// Unset every mark but keep the slots, which compiled annotations refer to.
    pub fn unset_all(&mut self) {
        for v in self.vals.iter_mut() {
            *v = None;
        }
    }

    /// The slot for a name, created if new (the mark stays unset).
    pub fn slot(&mut self, n: &str) -> u32 {
        if let Some(&s) = self.index.get(n) {
            return s;
        }
        let s = self.names.len() as u32;
        self.index.insert(n.to_string(), s);
        self.names.push(n.to_string());
        self.vals.push(None);
        s
    }
    pub fn get(&self, n: &str) -> Option<&i64> {
        self.index.get(n).and_then(|&s| self.vals[s as usize].as_ref())
    }
    pub fn contains_key(&self, n: &str) -> bool {
        self.get(n).is_some()
    }
    pub fn insert(&mut self, n: String, v: i64) {
        let s = self.slot(&n);
        self.vals[s as usize] = Some(v);
    }
    #[inline]
    pub fn get_slot(&self, s: u32) -> Option<i64> {
        self.vals[s as usize]
    }
    #[inline]
    pub fn set_slot(&mut self, s: u32, v: Option<i64>) {
        self.vals[s as usize] = v;
    }
    pub fn name(&self, s: u32) -> &str {
        &self.names[s as usize]
    }
    /// The marks that are set, in slot order.
    pub fn iter(&self) -> impl Iterator<Item = (&String, &i64)> {
        self.names.iter().zip(&self.vals).filter_map(|(n, v)| v.as_ref().map(|v| (n, v)))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Eof {
    /// Set the cell to 0 on end of input.
    Zero,
    /// Leave the cell unchanged.
    Keep,
    /// Set the cell to its maximum value (-1).
    Max,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Overflow {
    Wrap,
    Error,
}

#[derive(Clone, Debug, Serialize)]
pub struct Config {
    pub cells: u32,
    pub overflow: Overflow,
    pub eof: Eof,
    /// Allow the pointer to go left of cell 0.
    pub negative: bool,
    pub tape_limit: usize,
    pub max_steps: Option<u64>,
    pub timeout: Option<f64>,
    pub max_output: usize,
    pub asserts: bool,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            cells: 8,
            overflow: Overflow::Wrap,
            eof: Eof::Zero,
            negative: false,
            tape_limit: 1 << 24,
            max_steps: None,
            timeout: Some(10.0),
            max_output: 1 << 20,
            asserts: true,
        }
    }
}

impl Config {
    pub fn set(&mut self, key: &str, val: &str) -> Result<(), String> {
        let bad = || format!("bad value `{val}` for `{key}`");
        match key.replace('-', "_").as_str() {
            "cells" => {
                let b: u32 = val.parse().map_err(|_| bad())?;
                if ![8, 16, 32].contains(&b) {
                    return Err(format!("cells must be 8, 16 or 32 (got {val})"));
                }
                self.cells = b;
            }
            "overflow" => {
                self.overflow = match val {
                    "wrap" => Overflow::Wrap,
                    "error" => Overflow::Error,
                    _ => return Err(format!("overflow must be wrap or error (got {val})")),
                }
            }
            "eof" => {
                self.eof = match val {
                    "zero" | "0" => Eof::Zero,
                    "keep" | "unchanged" => Eof::Keep,
                    "max" | "-1" => Eof::Max,
                    _ => return Err(format!("eof must be zero, keep or max (got {val})")),
                }
            }
            "negative" => {
                self.negative = match val {
                    "error" => false,
                    "allow" => true,
                    _ => return Err(format!("negative must be error or allow (got {val})")),
                }
            }
            "tape_limit" => self.tape_limit = val.parse().map_err(|_| bad())?,
            "max_steps" => self.max_steps = Some(val.parse().map_err(|_| bad())?),
            "timeout" => {
                let t: f64 = val.parse().map_err(|_| bad())?;
                self.timeout = if t <= 0.0 { None } else { Some(t) };
            }
            "max_output" => self.max_output = val.parse().map_err(|_| bad())?,
            _ => return Err(format!("unknown config key `{key}`")),
        }
        Ok(())
    }

    pub fn mask(&self) -> u32 {
        if self.cells == 32 { u32::MAX } else { (1u32 << self.cells) - 1 }
    }
}

#[derive(Clone, Debug, Serialize, PartialEq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Fault {
    NegativePointer,
    TapeLimit { limit: usize },
    Overflow { value: i64 },
    Underflow { value: i64 },
    StepLimit { limit: u64 },
    Timeout { seconds: f64 },
    OutputLimit { limit: usize },
    AssertFailed {
        annotation: String,
        failed: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        actual: Option<i64>,
        #[serde(skip_serializing_if = "Option::is_none")]
        note: Option<String>,
    },
}

impl Fault {
    pub fn kind(&self) -> &'static str {
        match self {
            Fault::NegativePointer => "negative_pointer",
            Fault::TapeLimit { .. } => "tape_limit",
            Fault::Overflow { .. } => "overflow",
            Fault::Underflow { .. } => "underflow",
            Fault::StepLimit { .. } => "step_limit",
            Fault::Timeout { .. } => "timeout",
            Fault::OutputLimit { .. } => "output_limit",
            Fault::AssertFailed { .. } => "assert_failed",
        }
    }
    pub fn is_limit(&self) -> bool {
        matches!(self, Fault::StepLimit { .. } | Fault::Timeout { .. } | Fault::OutputLimit { .. })
    }
    pub fn message(&self) -> String {
        match self {
            Fault::NegativePointer => "pointer moved left of cell 0 (use --negative allow to permit)".into(),
            Fault::TapeLimit { limit } => format!("tape grew beyond {limit} cells"),
            Fault::Overflow { value } => format!("cell overflow (would become {value})"),
            Fault::Underflow { value } => format!("cell underflow (would become {value})"),
            Fault::StepLimit { limit } => format!("step limit {limit} reached"),
            Fault::Timeout { seconds } => format!("timeout after {seconds}s (likely an infinite loop; see the location below)"),
            Fault::OutputLimit { limit } => format!("output exceeded {limit} bytes"),
            Fault::AssertFailed { annotation, failed, actual, note } => match (actual, note) {
                (_, Some(n)) => format!("assertion {{{annotation}}} failed: `{failed}`: {n}"),
                (Some(a), None) => format!("assertion {{{annotation}}} failed: `{failed}` but actual value is {a}"),
                (None, None) => format!("assertion {{{annotation}}} failed: `{failed}`"),
            },
        }
    }
}

pub struct Machine {
    pub tape: Vec<u32>,
    /// Index in `tape` of logical cell 0.
    pub org: usize,
    pub idx: usize,
    pub max: u32,
    pub cfg: Config,
    pub out: Vec<u8>,
    pub input: Vec<u8>,
    pub inpos: usize,
    pub steps: u64,
    /// Positions recorded by `{mark NAME}`.
    pub marks: Marks,
    /// The slot of the mark set most recently.
    pub last_mark: Option<u32>,
    /// The last byte `,` read (-1 before any read and after reading past the end).
    pub last_in: i64,
    /// `{layout}` names.
    pub names: FxMap<String, Addr>,
    /// Open `{requires}` contracts, innermost last.
    pub frames: Vec<Frame>,
    /// Set by `bfdev prove`: cells outside this set must not be read by annotations.
    pub watch: Option<Watch>,
}

/// What a `{requires}` saved for its `{ensures}`.
#[derive(Clone, Debug, Default)]
pub struct Frame {
    pub olds: Vec<i64>,
    /// Cells that must still hold these values at `{ensures}` (logical index, value).
    pub keep: Vec<(i64, u32)>,
}

/// The cells a contract names; reading any other cell is noted in `hit`.
#[derive(Debug)]
pub struct Watch {
    pub lo: i64,
    pub inside: Vec<bool>,
    pub hit: std::cell::Cell<Option<i64>>,
}

impl Watch {
    pub fn contains(&self, i: i64) -> bool {
        let k = i - self.lo;
        k >= 0 && (k as usize) < self.inside.len() && self.inside[k as usize]
    }
    #[inline]
    pub fn note(&self, i: i64) {
        if !self.contains(i) && self.hit.get().is_none() {
            self.hit.set(Some(i));
        }
    }
}

impl Machine {
    pub fn new(cfg: Config, input: Vec<u8>) -> Machine {
        let len = 1024.min(cfg.tape_limit.max(1));
        Machine {
            tape: vec![0; len],
            org: 0,
            idx: 0,
            max: cfg.mask(),
            cfg,
            out: Vec::new(),
            input,
            inpos: 0,
            steps: 0,
            marks: Marks::default(),
            last_mark: None,
            last_in: -1,
            names: FxMap::default(),
            frames: Vec::new(),
            watch: None,
        }
    }

    /// Set initial cells (from logical 0) and the pointer.
    pub fn set_initial(&mut self, cells: &[u32], ptr: i64) -> Result<(), String> {
        for (i, &v) in cells.iter().enumerate() {
            if v > self.max {
                return Err(format!("initial cell @{i}={v} does not fit in {} bits", self.cfg.cells));
            }
            let rel = i as i64 + self.org as i64 - self.idx as i64;
            self.ensure(rel, rel).map_err(|f| f.message())?;
            let j = (i as i64 + self.org as i64) as usize;
            self.tape[j] = v;
        }
        let rel = ptr + self.org as i64 - self.idx as i64;
        self.ensure(rel, rel).map_err(|f| f.message())?;
        self.idx = (ptr + self.org as i64) as usize;
        Ok(())
    }

    /// The name of the mark set most recently.
    pub fn last_mark_name(&self) -> Option<String> {
        self.last_mark.map(|s| self.marks.name(s).to_string())
    }

    /// Set the cell at a logical index, growing the tape if needed.
    pub fn poke(&mut self, logical: i64, v: u32) -> Result<(), String> {
        let rel = logical + self.org as i64 - self.idx as i64;
        self.ensure(rel, rel).map_err(|f| f.message())?;
        let j = (logical + self.org as i64) as usize;
        self.tape[j] = v;
        Ok(())
    }

    #[inline(always)]
    pub fn ptr(&self) -> i64 {
        self.idx as i64 - self.org as i64
    }

    #[inline(always)]
    pub fn cell(&self) -> u32 {
        self.tape[self.idx]
    }

    #[inline(always)]
    pub fn set(&mut self, v: u32) {
        self.tape[self.idx] = v;
    }

    #[inline(always)]
    pub fn move_by(&mut self, d: i64) -> Result<(), Fault> {
        let n = self.idx as i64 + d;
        if n >= 0 && (n as usize) < self.tape.len() {
            self.idx = n as usize;
            Ok(())
        } else {
            self.move_slow(n)
        }
    }

    #[cold]
    fn move_slow(&mut self, n: i64) -> Result<(), Fault> {
        if n < 0 {
            if !self.cfg.negative {
                return Err(Fault::NegativePointer);
            }
            let extra = self.grow_left((-n) as usize)?;
            self.idx = (n + extra as i64) as usize;
        } else {
            self.grow_right(n as usize + 1)?;
            self.idx = n as usize;
        }
        Ok(())
    }

    /// Make sure cells idx+lo ..= idx+hi exist (may shift indices when growing left).
    #[inline]
    pub fn ensure(&mut self, lo: i64, hi: i64) -> Result<(), Fault> {
        let a = self.idx as i64 + lo;
        if a < 0 {
            if !self.cfg.negative {
                return Err(Fault::NegativePointer);
            }
            self.grow_left((-a) as usize)?;
        }
        let b = self.idx as i64 + hi;
        if b >= self.tape.len() as i64 {
            self.grow_right(b as usize + 1)?;
        }
        Ok(())
    }

    /// Prepend at least `need` cells; returns how many were added.
    fn grow_left(&mut self, need: usize) -> Result<usize, Fault> {
        let len = self.tape.len();
        if len + need > self.cfg.tape_limit {
            return Err(Fault::TapeLimit { limit: self.cfg.tape_limit });
        }
        let extra = need.max(len).min(self.cfg.tape_limit - len);
        let mut t = vec![0u32; extra + len];
        t[extra..].copy_from_slice(&self.tape);
        self.tape = t;
        self.org += extra;
        self.idx += extra;
        Ok(extra)
    }

    fn grow_right(&mut self, min_len: usize) -> Result<(), Fault> {
        if min_len > self.cfg.tape_limit {
            return Err(Fault::TapeLimit { limit: self.cfg.tape_limit });
        }
        let new_len = min_len.max(self.tape.len() * 2).min(self.cfg.tape_limit);
        self.tape.resize(new_len, 0);
        Ok(())
    }

    #[inline(always)]
    fn norm(&self, v: i64) -> Result<u32, Fault> {
        match self.cfg.overflow {
            Overflow::Wrap => Ok((v & self.max as i64) as u32),
            Overflow::Error => {
                if v < 0 {
                    Err(Fault::Underflow { value: v })
                } else if v > self.max as i64 {
                    Err(Fault::Overflow { value: v })
                } else {
                    Ok(v as u32)
                }
            }
        }
    }

    #[inline(always)]
    /// Add without wrapping, whatever the config says (inside `{nowrap}`).
    pub fn add_checked(&mut self, d: i64) -> Result<(), Fault> {
        let v = self.tape[self.idx] as i64 + d;
        if v < 0 {
            return Err(Fault::Underflow { value: v });
        }
        if v > self.max as i64 {
            return Err(Fault::Overflow { value: v });
        }
        self.tape[self.idx] = v as u32;
        Ok(())
    }

    pub fn add(&mut self, d: i64) -> Result<(), Fault> {
        let v = self.norm(self.tape[self.idx] as i64 + d)?;
        self.tape[self.idx] = v;
        Ok(())
    }

    /// The value a cell at a relative offset would get after adding `d` (caller must `ensure` first).
    #[inline(always)]
    pub fn peek_add(&self, off: i64, d: i64) -> Result<u32, Fault> {
        let j = (self.idx as i64 + off) as usize;
        self.norm(self.tape[j] as i64 + d)
    }

    #[inline(always)]
    pub fn write_at(&mut self, off: i64, v: u32) {
        let j = (self.idx as i64 + off) as usize;
        self.tape[j] = v;
    }

    /// Put the pointer at a logical position that is already allocated.
    pub fn place(&mut self, logical: i64) {
        self.idx = (logical + self.org as i64) as usize;
    }

    #[inline]
    pub fn read(&mut self) {
        if self.inpos < self.input.len() {
            let b = self.input[self.inpos] as u32 & self.max;
            self.inpos += 1;
            self.last_in = b as i64;
            self.set(b);
        } else {
            self.last_in = -1;
            match self.cfg.eof {
                Eof::Zero => self.set(0),
                Eof::Keep => {}
                Eof::Max => self.set(self.max),
            }
        }
    }

    #[inline]
    pub fn write(&mut self) -> Result<(), Fault> {
        if self.out.len() >= self.cfg.max_output {
            return Err(Fault::OutputLimit { limit: self.cfg.max_output });
        }
        self.out.push(self.cell() as u8);
        Ok(())
    }

    /// Value of the cell at a logical index (0 if never allocated).
    pub fn at(&self, logical: i64) -> u32 {
        if let Some(w) = &self.watch {
            w.note(logical);
        }
        let i = logical + self.org as i64;
        if i < 0 || i >= self.tape.len() as i64 { 0 } else { self.tape[i as usize] }
    }

    /// Logical indices of the lowest and highest non-zero cells.
    pub fn nonzero_extent(&self) -> Option<(i64, i64)> {
        let lo = self.tape.iter().position(|&v| v != 0)?;
        let hi = self.tape.iter().rposition(|&v| v != 0)?;
        Some((lo as i64 - self.org as i64, hi as i64 - self.org as i64))
    }

    /// Logical cell index of an address.
    pub fn resolve(&self, a: &Addr) -> Result<i64, String> {
        self.resolve_depth(a, 0)
    }

    fn resolve_depth(&self, a: &Addr, depth: u32) -> Result<i64, String> {
        match &a.base {
            Base::Abs => Ok(a.off),
            Base::Ptr => Ok(self.ptr() + a.off),
            Base::Name(n) => {
                if let Some(v) = self.marks.get(n) {
                    return Ok(v + a.off);
                }
                if let Some(t) = self.names.get(n) {
                    if depth > 8 {
                        return Err(format!("layout name `{n}` refers to itself"));
                    }
                    return self.resolve_depth(t, depth + 1).map(|v| v + a.off);
                }
                Err(format!("`{n}` is not known yet (no {{mark {n}}} has run and it is not a {{layout}} name)"))
            }
        }
    }

    /// Value of an expression. A bare name is a `{layout}` cell's value, or else a mark's position.
    pub fn value(&self, e: &Expr) -> Result<i64, String> {
        Ok(match e {
            Expr::Int(v) => *v,
            Expr::Ptr => self.ptr(),
            Expr::Cell => self.at(self.ptr()) as i64,
            Expr::Steps => self.steps as i64,
            Expr::Out => self.out.len() as i64,
            Expr::Read => self.inpos as i64,
            Expr::Last => self.last_in,
            Expr::At(a) => self.at(self.resolve(a)?) as i64,
            Expr::OldRef(k) => match self.frames.last().and_then(|f| f.olds.get(*k as usize)) {
                Some(v) => *v,
                None => return Err("old(...) has no saved value here (its {requires} did not run)".into()),
            },
            Expr::Old(_) => return Err("old(...) is only allowed inside a contract".into()),
            Expr::Name(n) => {
                if let Some(a) = self.names.get(n) {
                    self.at(self.resolve(a)?) as i64
                } else if let Some(m) = self.marks.get(n) {
                    *m
                } else {
                    return Err(format!("`{n}` is not known yet (no {{mark {n}}} has run and it is not a {{layout}} name)"));
                }
            }
            Expr::Neg(x) => self.value(x)?.checked_neg().ok_or("arithmetic overflow")?,
            Expr::Bin(op, a, b) => op.apply(self.value(a)?, self.value(b)?)?,
            Expr::Cmp(op, a, b) => op.apply(self.value(a)?, self.value(b)?) as i64,
            Expr::Ite(c, a, b) => {
                if self.value(c)? != 0 {
                    self.value(a)?
                } else {
                    self.value(b)?
                }
            }
            Expr::Pos(a) => self.resolve(a)?,
            Expr::AtPos(x) => self.at(self.value(x)?) as i64,
            Expr::Next0(x) => {
                // Cells past the end of the tape are 0, so this stops.
                let mut i = self.value(x)?;
                let end = self.tape.len() as i64 - self.org as i64;
                while i < end && self.at(i) != 0 {
                    i += 1;
                }
                i
            }
            Expr::Prev0(x) => {
                let mut i = self.value(x)?;
                let start = -(self.org as i64);
                while self.at(i) != 0 {
                    i -= 1;
                    if i < start && !self.cfg.negative {
                        return Err("prev0: no zero cell left of the position before cell 0".into());
                    }
                }
                i
            }
        })
    }

    /// The two ends of a range condition, as cell numbers.
    fn range_ends(&self, c: &Cond) -> Result<Option<(i64, i64)>, String> {
        Ok(match &c.lhs {
            Lhs::Range(a, b) => Some((self.resolve(a)?, self.resolve(b)?)),
            Lhs::Span(a, b) => Some((self.value(a)?, self.value(b)?)),
            Lhs::Expr(_) => None,
        })
    }

    /// Evaluate a condition: Ok((holds, actual value)) or Err(why it cannot be evaluated).
    pub fn eval(&self, c: &Cond) -> Result<(bool, i64), String> {
        let want = self.value(&c.rhs)?;
        let v = match &c.lhs {
            Lhs::Range(..) | Lhs::Span(..) => {
                let (a, b) = self.range_ends(c)?.unwrap();
                if b - a > 1_000_000 {
                    return Err("range is too large".into());
                }
                for i in a..=b {
                    let v = self.at(i) as i64;
                    if !c.op.apply(v, want) {
                        return Ok((false, v));
                    }
                }
                return Ok((true, want));
            }
            Lhs::Expr(e) => self.value(e)?,
        };
        Ok((c.op.apply(v, want), v))
    }

    /// A clearer description of a failed condition, where the bare value is not enough.
    fn explain(&self, c: &Cond, v: i64) -> Option<String> {
        let want = self.value(&c.rhs).ok()?;
        match &c.lhs {
            Lhs::Range(..) | Lhs::Span(..) => {
                let (a, b) = self.range_ends(c).ok()??;
                let i = (a..=b).find(|&i| !c.op.apply(self.at(i) as i64, want))?;
                Some(format!("cell @{i} is {v} (range @{a}..@{b})"))
            }
            Lhs::Expr(Expr::Ptr) if c.rhs.name_plus_const().is_some_and(|(n, _)| !self.names.contains_key(n)) => {
                let (n, _) = c.rhs.name_plus_const()?;
                let m = *self.marks.get(n)?;
                let d = v - m;
                let rel = if d == 0 { n.to_string() } else { format!("{n}{d:+}") };
                Some(format!("the pointer is at {rel} ({v}; {n}={m})"))
            }
            Lhs::Expr(e) => {
                let mut parts = Vec::new();
                if !matches!(e, Expr::Int(_) | Expr::Ptr | Expr::Cell | Expr::Steps | Expr::Out | Expr::Read | Expr::Last) {
                    parts.push(format!("left side is {v}"));
                }
                if c.rhs.constant().is_none() {
                    parts.push(format!("right side is {want}"));
                }
                let mut cells = Vec::new();
                self.cells_in(e, &mut cells);
                self.cells_in(&c.rhs, &mut cells);
                if !cells.is_empty() {
                    parts.push(cells.join(" "));
                }
                (!parts.is_empty()).then(|| parts.join("; "))
            }
        }
    }

    /// "name=@3:5"-style notes for the cells an expression reads.
    fn cells_in(&self, e: &Expr, out: &mut Vec<String>) {
        match e {
            Expr::At(a) => {
                if let Ok(i) = self.resolve(a) {
                    out.push(format!("@{i}={}", self.at(i)));
                }
            }
            Expr::Name(n) => {
                if let Some(a) = self.names.get(n) {
                    if let Ok(i) = self.resolve(a) {
                        out.push(format!("{n}(@{i})={}", self.at(i)));
                    }
                } else if let Some(m) = self.marks.get(n) {
                    out.push(format!("{n}={m}"));
                }
            }
            Expr::Neg(x) => self.cells_in(x, out),
            Expr::Bin(_, a, b) | Expr::Cmp(_, a, b) => {
                self.cells_in(a, out);
                self.cells_in(b, out);
            }
            Expr::Ite(c, a, b) => {
                self.cells_in(c, out);
                self.cells_in(a, out);
                self.cells_in(b, out);
            }
            Expr::Last => out.push(format!("last={}", self.last_in)),
            _ => {}
        }
    }

    /// Check an annotation's conditions (if assertions are on), then record its marks.
    pub fn apply_annotation(&mut self, a: &Annotation) -> Result<(), Fault> {
        match a.kind {
            AnnKind::Assert | AnnKind::Invariant => self.check_conds(a)?,
            AnnKind::Requires => {
                self.set_marks(a)?;
                if self.cfg.asserts {
                    self.check_conds(a)?;
                    let fail = |note: String, what: &str| Fault::AssertFailed {
                        annotation: a.text.clone(),
                        failed: what.to_string(),
                        actual: None,
                        note: Some(note),
                    };
                    let mut f = Frame::default();
                    for e in &a.olds {
                        f.olds.push(self.value(e).map_err(|e| fail(e, "old(...)"))?);
                    }
                    if let Some(mods) = &a.modifies {
                        let mut may: Vec<(i64, i64)> = Vec::new();
                        for (x, y) in mods {
                            may.push((self.resolve(x).map_err(|e| fail(e, "modifies"))?, self.resolve(y).map_err(|e| fail(e, "modifies"))?));
                        }
                        for (x, y) in &a.modifies_spans {
                            may.push((self.value(x).map_err(|e| fail(e, "modifies"))?, self.value(y).map_err(|e| fail(e, "modifies"))?));
                        }
                        let mut named: Vec<(i64, i64)> = Vec::new();
                        for (x, y) in &a.keep_spans {
                            named.push((self.value(x).map_err(|e| fail(e, "modifies"))?, self.value(y).map_err(|e| fail(e, "modifies"))?));
                        }
                        for (x, y) in named {
                            for i in x..=y.min(x + 100_000) {
                                if !may.iter().any(|&(a, b)| a <= i && i <= b) && !f.keep.iter().any(|&(j, _)| j == i) {
                                    f.keep.push((i, self.at(i)));
                                }
                            }
                        }
                        for (x, y) in &a.keep {
                            let (x, y) = (self.resolve(x).map_err(|e| fail(e, "modifies"))?, self.resolve(y).map_err(|e| fail(e, "modifies"))?);
                            for i in x..=y.min(x + 100_000) {
                                if !may.iter().any(|&(a, b)| a <= i && i <= b) && !f.keep.iter().any(|&(j, _)| j == i) {
                                    f.keep.push((i, self.at(i)));
                                }
                            }
                        }
                    }
                    self.frames.push(f);
                }
                return Ok(());
            }
            AnnKind::Ensures => {
                if self.cfg.asserts {
                    self.check_conds(a)?;
                    if let Some(f) = self.frames.last() {
                        if let Some(&(i, v)) = f.keep.iter().find(|&&(i, v)| self.at(i) != v) {
                            return Err(Fault::AssertFailed {
                                annotation: a.text.clone(),
                                failed: "modifies".into(),
                                actual: Some(self.at(i) as i64),
                                note: Some(format!("cell @{i} changed from {v} to {}, but the contract does not list it in `modifies`", self.at(i))),
                            });
                        }
                    }
                    self.frames.pop();
                }
            }
        }
        self.set_marks(a)
    }

    fn check_conds(&mut self, a: &Annotation) -> Result<(), Fault> {
        if self.cfg.asserts {
            for c in &a.conds {
                match self.eval(c) {
                    Ok((true, _)) => {}
                    Ok((false, v)) => {
                        return Err(Fault::AssertFailed {
                            annotation: a.text.clone(),
                            failed: c.text.clone(),
                            actual: Some(v),
                            note: self.explain(c, v),
                        });
                    }
                    Err(e) => {
                        return Err(Fault::AssertFailed { annotation: a.text.clone(), failed: c.text.clone(), actual: None, note: Some(e) });
                    }
                }
            }
        }
        Ok(())
    }

    fn set_marks(&mut self, a: &Annotation) -> Result<(), Fault> {
        for (n, e) in &a.marks {
            let v = match e {
                None => self.ptr(),
                Some(e) => self.value(e).map_err(|err| Fault::AssertFailed {
                    annotation: a.text.clone(),
                    failed: format!("mark {n}"),
                    actual: None,
                    note: Some(err),
                })?,
            };
            let slot = self.marks.slot(n);
            self.marks.set_slot(slot, Some(v));
            self.last_mark = Some(slot);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wraps_and_errors() {
        let mut m = Machine::new(Config::default(), vec![]);
        m.add(-1).unwrap();
        assert_eq!(m.cell(), 255);
        let cfg = Config { overflow: Overflow::Error, ..Config::default() };
        let mut m = Machine::new(cfg, vec![]);
        assert_eq!(m.add(-1), Err(Fault::Underflow { value: -1 }));
        let cfg = Config { cells: 16, ..Config::default() };
        let mut m = Machine::new(cfg, vec![]);
        m.add(-1).unwrap();
        assert_eq!(m.cell(), 65535);
    }

    #[test]
    fn negative_tape() {
        let mut m = Machine::new(Config::default(), vec![]);
        assert_eq!(m.move_by(-1), Err(Fault::NegativePointer));
        let cfg = Config { negative: true, ..Config::default() };
        let mut m = Machine::new(cfg, vec![]);
        m.add(5).unwrap();
        m.move_by(-3000).unwrap();
        m.add(7).unwrap();
        assert_eq!(m.ptr(), -3000);
        m.move_by(3000).unwrap();
        assert_eq!(m.cell(), 5);
        assert_eq!(m.at(-3000), 7);
        assert_eq!(m.nonzero_extent(), Some((-3000, 0)));
    }

    #[test]
    fn grows_right_and_limits() {
        let cfg = Config { tape_limit: 2000, ..Config::default() };
        let mut m = Machine::new(cfg, vec![]);
        m.move_by(1500).unwrap();
        assert_eq!(m.move_by(600), Err(Fault::TapeLimit { limit: 2000 }));
    }

    #[test]
    fn initial_state() {
        let mut m = Machine::new(Config::default(), vec![]);
        m.set_initial(&[1, 2, 3], 2).unwrap();
        assert_eq!(m.cell(), 3);
        assert_eq!(m.at(0), 1);
    }
}
