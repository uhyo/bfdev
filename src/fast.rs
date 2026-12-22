//! Optimizing interpreter. Folds runs, recognises clear/move/multiply loops and
//! scan loops, while keeping the step count equal to the number of BF commands
//! the plain interpreter would execute.

use crate::machine::{Fault, Machine};
use crate::source::{Cmd, OpKind, Program};
use std::collections::{BTreeMap, HashSet};
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub enum Ir {
    Add(i64),
    /// An add inside `{nowrap}`: faults instead of wrapping.
    AddChecked(i64),
    Move(i64),
    Out,
    In,
    /// `[`: index of the matching Close in the IR.
    Open(u32),
    /// `]`: index of the matching Open in the IR.
    Close(u32),
    /// A loop whose body only adds to fixed offsets and changes the loop cell by `step` (±1).
    /// `pre`: a move folded in front of the loop (`pre_n` commands).
    Mul { step: i64, targets: Vec<(i64, i64)>, lo: i64, hi: i64, body: u32, pre: i64, pre_n: u32 },
    /// `[>]`, `[<<]`, ...: move by `stride` until a zero cell.
    Scan { stride: i64, body: u32, pre: i64, pre_n: u32 },
    /// A move followed by `[` (the move takes `n - 1` commands).
    MoveOpen(i64, u32),
    /// A move followed by `]`.
    MoveClose(i64, u32),
    /// A straight run of `+ - < >`: add to cells at offsets, then move by `net`.
    /// `lo..=hi` are the offsets the run passes through. `range` (only with
    /// overflow=error) is the lowest and highest running total each cell reaches.
    Block { adds: Vec<(i64, i64)>, net: i64, lo: i64, hi: i64, range: Vec<(i64, i64)> },
    Marker,
    Assert(u32),
    /// A breakpoint requested on the command line (stop before the next op).
    Break,
}

#[derive(Clone, Debug)]
pub struct IrOp {
    pub ir: Ir,
    /// Index into `Program::ops` of the first source op this covers.
    pub src: u32,
    /// Number of source commands folded into this op (for Add/Move).
    pub n: u32,
}

pub enum Halt {
    End,
    Fault(Fault),
    Break,
    Marker,
}



pub fn compile(p: &Program, wrap: bool, negative: bool, barriers: &HashSet<usize>) -> Vec<IrOp> {
    compile_with(p, wrap, negative, barriers, true)
}

/// `fuse` folds a move into the bracket or loop after it. (Folding a run into the
/// `]` after it measured slower: the separate `]` branch predicts better.) `profile` turns it off so that every loop keeps its own ops.
pub fn compile_with(p: &Program, wrap: bool, negative: bool, barriers: &HashSet<usize>, fuse: bool) -> Vec<IrOp> {
    let ops = &p.ops;
    let mut out: Vec<IrOp> = Vec::new();
    let mut stack: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < ops.len() {
        if barriers.contains(&i) {
            out.push(IrOp { ir: Ir::Break, src: i as u32, n: 0 });
        }
        match ops[i].kind {
            OpKind::Marker => {
                out.push(IrOp { ir: Ir::Marker, src: i as u32, n: 0 });
                i += 1;
            }
            OpKind::Assert(a) => {
                out.push(IrOp { ir: Ir::Assert(a), src: i as u32, n: 0 });
                i += 1;
            }
            OpKind::Cmd(Cmd::Inc | Cmd::Dec | Cmd::Left | Cmd::Right) if block_at(p, i, barriers).is_some() => {
                let (ir, j) = block_at(p, i, barriers).unwrap();
                out.push(IrOp { ir, src: i as u32, n: (j - i) as u32 });
                i = j;
            }
            OpKind::Cmd(c @ (Cmd::Inc | Cmd::Dec | Cmd::Left | Cmd::Right)) => {
                let is_move = matches!(c, Cmd::Left | Cmd::Right);
                // Inside {nowrap}: + and - never wrap, so runs of one sign only.
                let checked = !is_move && p.is_checked(i);
                let mixed_ok = if is_move { negative } else { wrap && !checked };
                let mut d = 0i64;
                let mut j = i;
                while j < ops.len() && (j == i || !barriers.contains(&j)) {
                    let OpKind::Cmd(k) = ops[j].kind else { break };
                    let delta = match (is_move, k) {
                        (false, Cmd::Inc) | (true, Cmd::Right) => 1,
                        (false, Cmd::Dec) | (true, Cmd::Left) => -1,
                        _ => break,
                    };
                    if (!mixed_ok && k != c) || (!is_move && p.is_checked(j) != checked) {
                        break;
                    }
                    d += delta;
                    j += 1;
                }
                let ir = if is_move {
                    Ir::Move(d)
                } else if checked {
                    Ir::AddChecked(d)
                } else {
                    Ir::Add(d)
                };
                out.push(IrOp { ir, src: i as u32, n: (j - i) as u32 });
                i = j;
            }
            OpKind::Cmd(Cmd::Out) => {
                out.push(IrOp { ir: Ir::Out, src: i as u32, n: 1 });
                i += 1;
            }
            OpKind::Cmd(Cmd::In) => {
                out.push(IrOp { ir: Ir::In, src: i as u32, n: 1 });
                i += 1;
            }
            OpKind::Cmd(Cmd::Open) => {
                let close = p.jump[i] as usize;
                let pre = match out.last() {
                    Some(IrOp { ir: Ir::Move(d), src, n }) if fuse => Some((*d, *src, *n)),
                    _ => None,
                };
                if let Some(mut ir) = try_optimize(p, i, close, wrap, barriers) {
                    let mut src = i as u32;
                    let mut n = (close - i + 1) as u32;
                    if let Some((d, s0, n0)) = pre {
                        out.pop();
                        match &mut ir {
                            Ir::Mul { pre, pre_n, .. } | Ir::Scan { pre, pre_n, .. } => {
                                *pre = d;
                                *pre_n = n0;
                            }
                            _ => unreachable!(),
                        }
                        src = s0;
                        n += n0;
                    }
                    out.push(IrOp { ir, src, n });
                    i = close + 1;
                } else if let Some((d, s0, n0)) = pre {
                    out.pop();
                    stack.push(out.len());
                    out.push(IrOp { ir: Ir::MoveOpen(d, 0), src: s0, n: n0 + 1 });
                    i += 1;
                } else {
                    stack.push(out.len());
                    out.push(IrOp { ir: Ir::Open(0), src: i as u32, n: 1 });
                    i += 1;
                }
            }
            OpKind::Cmd(Cmd::Close) => {
                let o = stack.pop().expect("brackets are matched");
                let last = out.len() - 1;
                let here;
                match &mut out[last] {
                    IrOp { ir: Ir::Move(d), src, n } if fuse && last > o => {
                        let (d, src, n) = (*d, *src, *n);
                        out[last] = IrOp { ir: Ir::MoveClose(d, o as u32), src, n: n + 1 };
                        here = last;
                    }
                    _ => {
                        here = out.len();
                        out.push(IrOp { ir: Ir::Close(o as u32), src: i as u32, n: 1 });
                    }
                }
                match &mut out[o].ir {
                    Ir::Open(t) | Ir::MoveOpen(_, t) => *t = here as u32,
                    _ => unreachable!(),
                }
                i += 1;
            }
        }
    }
    out
}

/// A run of `+ - < >` starting at `i` that both moves and changes cells, as one Block.
fn block_at(p: &Program, i: usize, barriers: &HashSet<usize>) -> Option<(Ir, usize)> {
    let mut off = 0i64;
    let (mut lo, mut hi) = (0i64, 0i64);
    let mut cells: Vec<(i64, i64, i64, i64)> = Vec::new(); // offset, total, lowest, highest
    let (mut moves, mut adds) = (false, false);
    let mut j = i;
    while j < p.ops.len() && (j == i || !barriers.contains(&j)) {
        let OpKind::Cmd(c) = p.ops[j].kind else { break };
        if p.is_checked(j) && matches!(c, Cmd::Inc | Cmd::Dec) {
            break;
        }
        match c {
            Cmd::Left | Cmd::Right => {
                off += if c == Cmd::Right { 1 } else { -1 };
                lo = lo.min(off);
                hi = hi.max(off);
                moves = true;
            }
            Cmd::Inc | Cmd::Dec => {
                let d = if c == Cmd::Inc { 1 } else { -1 };
                match cells.iter_mut().find(|x| x.0 == off) {
                    Some(x) => {
                        x.1 += d;
                        x.2 = x.2.min(x.1);
                        x.3 = x.3.max(x.1);
                    }
                    None => cells.push((off, d, d.min(0), d.max(0))),
                }
                adds = true;
            }
            _ => break,
        }
        j += 1;
    }
    if !(moves && adds) {
        return None;
    }
    let ir = Ir::Block {
        adds: cells.iter().filter(|x| x.1 != 0).map(|x| (x.0, x.1)).collect(),
        net: off,
        lo,
        hi,
        range: cells.iter().map(|x| (x.0, x.2)).chain(cells.iter().map(|x| (x.0, x.3))).collect(),
    };
    Some((ir, j))
}

fn try_optimize(p: &Program, open: usize, close: usize, wrap: bool, barriers: &HashSet<usize>) -> Option<Ir> {
    if close == open + 1 {
        return None;
    }
    let mut off = 0i64;
    let (mut lo, mut hi) = (0i64, 0i64);
    let mut deltas: BTreeMap<i64, i64> = BTreeMap::new();
    let mut signs: BTreeMap<i64, (bool, bool)> = BTreeMap::new();
    for j in open + 1..close {
        if barriers.contains(&j) || (p.is_checked(j) && matches!(p.ops[j].kind, OpKind::Cmd(Cmd::Inc | Cmd::Dec))) {
            return None;
        }
        match p.ops[j].kind {
            OpKind::Cmd(Cmd::Inc) => {
                *deltas.entry(off).or_insert(0) += 1;
                signs.entry(off).or_default().0 = true;
            }
            OpKind::Cmd(Cmd::Dec) => {
                *deltas.entry(off).or_insert(0) -= 1;
                signs.entry(off).or_default().1 = true;
            }
            OpKind::Cmd(Cmd::Left) => off -= 1,
            OpKind::Cmd(Cmd::Right) => off += 1,
            _ => return None,
        }
        lo = lo.min(off);
        hi = hi.max(off);
    }
    // With overflow=error, a cell that goes both up and down inside the body
    // could fault part-way through an iteration; leave such loops unoptimized.
    if !wrap && signs.values().any(|&(up, down)| up && down) {
        return None;
    }
    let body = (close - open - 1) as u32;
    if off == 0 {
        let step = deltas.get(&0).copied().unwrap_or(0);
        if step == -1 || (step == 1 && wrap) {
            let targets: Vec<(i64, i64)> = deltas.iter().filter(|(o, d)| **o != 0 && **d != 0).map(|(o, d)| (*o, *d)).collect();
            return Some(Ir::Mul { step, targets, lo, hi, body, pre: 0, pre_n: 0 });
        }
        None
    } else if deltas.values().all(|d| *d == 0) && lo == off.min(0) && hi == off.max(0) {
        // Only monotonic bodies, so intermediate positions never pass the end points.
        Some(Ir::Scan { stride: off, body, pre: 0, pre_n: 0 })
    } else {
        None
    }
}

/// Re-run source ops `src..src+n` one command at a time until the fault happens again.
fn replay(p: &Program, m: &mut Machine, src: usize, n: usize, original: Fault) -> (Fault, usize) {
    use crate::step::{step, Ev};
    let mut pc = src;
    while pc >= src && pc < src + n {
        match step(p, m, &mut pc) {
            Err(f) => return (f, pc),
            Ok(Ev::Done) => break,
            Ok(_) => {}
        }
    }
    (original, src)
}

pub struct Exec {
    pub ir: Vec<IrOp>,
    pub ip: usize,
    /// Profiling: executions per IR op.
    pub counts: Vec<u64>,
    /// Profiling: steps spent per IR op.
    pub steps: Vec<u64>,
    /// Profiling: iterations performed by Mul/Scan ops.
    pub iters: Vec<u64>,
    deadline: Option<Instant>,
    /// Exact op index of the last fault (found by replaying the failing op step by step).
    fault_pc: Option<usize>,
    scratch: Vec<u32>,
    /// Annotations compiled on the first run.
    canns: Vec<crate::cann::CAnn>,
    undo: Vec<(u32, Option<i64>)>,
    /// Stop (as if at the end) when reaching this IR index.
    pub stop: usize,
    /// For `run_window`: the logical cells the program may touch (lowest, highest).
    pub window: (i64, i64),
    /// `reach` of each op, as tape offsets (lo > hi: touches nothing).
    reach_tab: Vec<(i64, i64)>,
}

const CHECK_EVERY: u32 = 1 << 20;

impl Exec {
    pub fn new(ir: Vec<IrOp>, timeout: Option<f64>, profile: bool) -> Exec {
        let n = if profile { ir.len() } else { 0 };
        Exec {
            ir,
            ip: 0,
            counts: vec![0; n],
            steps: vec![0; n],
            iters: vec![0; n],
            deadline: timeout.map(|t| Instant::now() + Duration::from_secs_f64(t)),
            fault_pc: None,
            scratch: Vec::new(),
            canns: Vec::new(),
            undo: Vec::new(),
            stop: usize::MAX,
            window: (i64::MIN, i64::MAX),
            reach_tab: Vec::new(),
        }
    }

    /// Index into `Program::ops` of the op about to run, or None at the end.
    pub fn pc(&self) -> Option<usize> {
        self.fault_pc.or_else(|| self.ir.get(self.ip).map(|o| o.src as usize))
    }

    /// Run until the end, a fault, or a stop. `resume` skips a Break/Marker we stopped at.
    pub fn run<const PROF: bool>(&mut self, m: &mut Machine, p: &Program, stop_markers: bool, resume: bool) -> Halt {
        self.run_impl::<PROF, false>(m, p, stop_markers, resume)
    }

    /// Like `run`, but stops with `Halt::Break` before an op that may touch a cell
    /// outside `window`. It may stop for an op that would only pass over such a cell,
    /// so a stop means "run it again more carefully", not a violation.
    pub fn run_window(&mut self, m: &mut Machine, p: &Program) -> Halt {
        self.run_impl::<false, true>(m, p, false, false)
    }

    /// The cells (relative to the pointer) an op may touch before it runs. A scan's
    /// end is only known afterwards: it is checked then.
    #[inline(always)]
    fn reach(op: &Ir) -> Option<(i64, i64)> {
        match op {
            Ir::Add(_) | Ir::AddChecked(_) | Ir::Out | Ir::In | Ir::Open(_) | Ir::Close(_) => Some((0, 0)),
            Ir::MoveOpen(d, _) | Ir::MoveClose(d, _) => Some((*d, *d)),
            Ir::Block { lo, hi, .. } => Some((*lo, *hi)),
            Ir::Mul { lo, hi, pre, .. } => Some((pre + lo, pre + hi)),
            Ir::Scan { pre, .. } => Some((*pre, *pre)),
            Ir::Move(_) | Ir::Marker | Ir::Assert(_) | Ir::Break => None,
        }
    }

    fn run_impl<const PROF: bool, const WIN: bool>(&mut self, m: &mut Machine, p: &Program, stop_markers: bool, resume: bool) -> Halt {
        let limit = m.cfg.max_steps.unwrap_or(u64::MAX);
        let max_seconds = m.cfg.timeout.unwrap_or(0.0);
        let mut budget = CHECK_EVERY;
        let mut ip = self.ip;
        if resume && matches!(self.ir.get(ip).map(|o| &o.ir), Some(Ir::Break | Ir::Marker)) {
            ip += 1;
        }
        macro_rules! bail {
            ($h:expr) => {{
                self.ip = ip;
                return $h;
            }};
        }
        self.fault_pc = None;
        let wrap = m.cfg.overflow == crate::machine::Overflow::Wrap;
        let mask = m.max as i64;
        if self.canns.len() != p.annots.len() {
            self.canns = crate::cann::compile_all(p, m);
        }
        if WIN && self.reach_tab.len() != self.ir.len() {
            self.reach_tab = self.ir.iter().map(|o| Self::reach(&o.ir).unwrap_or((1, 0))).collect();
        }
        let len = self.ir.len().min(self.stop);
        loop {
            if ip >= len {
                bail!(Halt::End);
            }
            if m.steps >= limit {
                bail!(Halt::Fault(Fault::StepLimit { limit }));
            }
            budget -= 1;
            if budget == 0 {
                budget = CHECK_EVERY;
                if let Some(d) = self.deadline {
                    if Instant::now() >= d {
                        bail!(Halt::Fault(Fault::Timeout { seconds: max_seconds }));
                    }
                }
            }
            let cur = ip;
            let before = m.steps;
            let op = &self.ir[ip];
            if WIN {
                let (a, b) = self.reach_tab[ip];
                let at = m.ptr();
                if a <= b && (at + a < self.window.0 || at + b > self.window.1) {
                    bail!(Halt::Break);
                }
            }
            // The common cases, inline: wrapping cells and moves inside the tape as it
            // is. Anything else (growing the tape, overflow=error, faults, I/O,
            // annotations, stops) goes to `slow`, which handles every op.
            let tlen = m.tape.len() as i64;
            let done = match &op.ir {
                Ir::Add(d) if wrap => {
                    let j = m.idx;
                    m.tape[j] = ((m.tape[j] as i64 + d) & mask) as u32;
                    m.steps += op.n as u64;
                    ip += 1;
                    true
                }
                Ir::Move(d) => {
                    let to = m.idx as i64 + d;
                    if to >= 0 && to < tlen {
                        m.idx = to as usize;
                        m.steps += op.n as u64;
                        ip += 1;
                        true
                    } else {
                        false
                    }
                }
                Ir::Open(t) => {
                    m.steps += 1;
                    ip = if m.tape[m.idx] == 0 { *t as usize + 1 } else { ip + 1 };
                    true
                }
                Ir::Close(t) => {
                    m.steps += 1;
                    ip = if m.tape[m.idx] != 0 { *t as usize + 1 } else { ip + 1 };
                    true
                }
                Ir::MoveOpen(d, t) => {
                    let to = m.idx as i64 + d;
                    if to >= 0 && to < tlen {
                        m.idx = to as usize;
                        m.steps += op.n as u64;
                        ip = if m.tape[m.idx] == 0 { *t as usize + 1 } else { ip + 1 };
                        true
                    } else {
                        false
                    }
                }
                Ir::MoveClose(d, t) => {
                    let to = m.idx as i64 + d;
                    if to >= 0 && to < tlen {
                        m.idx = to as usize;
                        m.steps += op.n as u64;
                        ip = if m.tape[m.idx] != 0 { *t as usize + 1 } else { ip + 1 };
                        true
                    } else {
                        false
                    }
                }
                Ir::Block { adds, net, lo, hi, .. } if wrap => {
                    let base = m.idx as i64;
                    if base + lo >= 0 && base + hi < tlen {
                        for (o, d) in adds {
                            let j = (base + o) as usize;
                            m.tape[j] = ((m.tape[j] as i64 + d) & mask) as u32;
                        }
                        m.idx = (base + net) as usize;
                        m.steps += op.n as u64;
                        ip += 1;
                        true
                    } else {
                        false
                    }
                }
                Ir::Mul { step, targets, lo, hi, body, pre, pre_n } if wrap => {
                    let base = m.idx as i64 + pre;
                    if base + lo >= 0 && base + hi < tlen {
                        m.idx = base as usize;
                        m.steps += *pre_n as u64;
                        let v = m.tape[m.idx];
                        if v != 0 {
                            let k = if *step == -1 { v as i64 } else { mask + 1 - v as i64 };
                            for (o, mul) in targets {
                                let j = (base + o) as usize;
                                m.tape[j] = ((m.tape[j] as i64 + k * mul) & mask) as u32;
                            }
                            m.tape[m.idx] = 0;
                            m.steps += 1 + k as u64 * (*body as u64 + 1);
                            if PROF {
                                self.iters[cur] += k as u64;
                            }
                        } else {
                            m.steps += 1;
                        }
                        ip += 1;
                        true
                    } else {
                        false
                    }
                }
                Ir::Scan { stride, body, pre, pre_n } => {
                    let start = m.idx as i64 + pre;
                    let mut at = start;
                    let mut k = 0u64;
                    let mut inside = at >= 0 && at < tlen;
                    while inside && m.tape[at as usize] != 0 {
                        at += stride;
                        k += 1;
                        inside = at >= 0 && at < tlen;
                    }
                    if inside {
                        m.idx = at as usize;
                        m.steps += *pre_n as u64 + 1 + k * (*body as u64 + 1);
                        if PROF {
                            self.iters[cur] += k;
                        }
                        ip += 1;
                    }
                    inside
                }
                _ => false,
            };
            if !done {
                match self.slow::<PROF>(m, p, ip, stop_markers, wrap) {
                    Ok(next) => ip = next,
                    Err(h) => bail!(h),
                }
            }
            if WIN && matches!(self.ir[cur].ir, Ir::Scan { .. }) {
                let at = m.ptr();
                if at < self.window.0 || at > self.window.1 {
                    bail!(Halt::Break);
                }
            }
            if PROF {
                self.counts[cur] += 1;
                self.steps[cur] += m.steps - before;
            }
        }
    }

    /// Run the op at `ip` in full generality. Returns the next ip, or why to stop.
    #[cold]
    #[inline(never)]
    fn slow<const PROF: bool>(&mut self, m: &mut Machine, p: &Program, ip: usize, stop_markers: bool, wrap: bool) -> Result<usize, Halt> {
        macro_rules! tr {
            ($e:expr) => {
                match $e {
                    Ok(v) => v,
                    Err(f) => return Err(Halt::Fault(f)),
                }
            };
        }
        // A fault inside a folded or optimized op: the machine is still in the state
        // from before that op, so re-run it one command at a time for the exact spot.
        macro_rules! rp {
            ($e:expr, $src:expr, $n:expr) => {
                match $e {
                    Ok(v) => v,
                    Err(f) => {
                        let (f2, pc2) = replay(p, m, $src as usize, $n as usize, f);
                        self.fault_pc = Some(pc2);
                        return Err(Halt::Fault(f2));
                    }
                }
            };
        }
        let cur = ip;
        let op = &self.ir[ip];
        let mut next = ip + 1;
        match &op.ir {
            Ir::Add(d) => {
                rp!(m.add(*d), op.src, op.n);
                m.steps += op.n as u64;
            }
            Ir::Move(d) => {
                rp!(m.move_by(*d), op.src, op.n);
                m.steps += op.n as u64;
            }
            Ir::AddChecked(d) => {
                rp!(m.add_checked(*d), op.src, op.n);
                m.steps += op.n as u64;
            }
            Ir::Out => {
                tr!(m.write());
                m.steps += 1;
            }
            Ir::In => {
                m.read();
                m.steps += 1;
            }
            Ir::Open(t) => {
                m.steps += 1;
                if m.cell() == 0 {
                    next = *t as usize + 1;
                }
            }
            Ir::Close(t) => {
                m.steps += 1;
                if m.cell() != 0 {
                    next = *t as usize + 1;
                }
            }
            Ir::Mul { step, targets, lo, hi, body, pre, pre_n } => {
                if *pre_n != 0 {
                    rp!(m.move_by(*pre), op.src, *pre_n);
                    m.steps += *pre_n as u64;
                }
                let (src, n) = (op.src + pre_n, op.n - pre_n);
                let v = m.cell();
                if v != 0 {
                    let k = if *step == -1 { v as i64 } else { m.max as i64 + 1 - v as i64 };
                    rp!(m.ensure(*lo, *hi), src, n);
                    self.scratch.clear();
                    for (o, mul) in targets {
                        let v = rp!(m.peek_add(*o, k * mul), src, n);
                        self.scratch.push(v);
                    }
                    for ((o, _), v) in targets.iter().zip(&self.scratch) {
                        m.write_at(*o, *v);
                    }
                    m.set(0);
                    m.steps += 1 + k as u64 * (*body as u64 + 1);
                    if PROF {
                        self.iters[cur] += k as u64;
                    }
                } else {
                    m.steps += 1;
                }
            }
            Ir::Scan { stride, body, pre, pre_n } => {
                if *pre_n != 0 {
                    rp!(m.move_by(*pre), op.src, *pre_n);
                    m.steps += *pre_n as u64;
                }
                let (src, n) = (op.src + pre_n, op.n - pre_n);
                let mut k = 0u64;
                let start = m.ptr();
                while m.cell() != 0 {
                    if let Err(f) = m.move_by(*stride) {
                        m.place(start);
                        rp!(Err::<(), Fault>(f), src, n);
                    }
                    k += 1;
                }
                m.steps += 1 + k * (*body as u64 + 1);
                if PROF {
                    self.iters[cur] += k;
                }
            }
            Ir::MoveOpen(d, t) => {
                rp!(m.move_by(*d), op.src, op.n - 1);
                m.steps += op.n as u64;
                if m.cell() == 0 {
                    next = *t as usize + 1;
                }
            }
            Ir::MoveClose(d, t) => {
                rp!(m.move_by(*d), op.src, op.n - 1);
                m.steps += op.n as u64;
                if m.cell() != 0 {
                    next = *t as usize + 1;
                }
            }
            Ir::Block { adds, net, lo, hi, range } => {
                rp!(m.ensure(*lo, *hi), op.src, op.n);
                if !wrap {
                    // A cell may go out of range part-way and come back.
                    for (o, d) in range {
                        rp!(m.peek_add(*o, *d), op.src, op.n);
                    }
                }
                for (o, d) in adds {
                    let v = rp!(m.peek_add(*o, *d), op.src, op.n);
                    m.write_at(*o, v);
                }
                rp!(m.move_by(*net), op.src, op.n);
                m.steps += op.n as u64;
            }
            Ir::Marker => {
                if stop_markers {
                    return Err(Halt::Marker);
                }
            }
            Ir::Assert(a) => {
                if !crate::cann::apply(m, &self.canns[*a as usize], &mut self.undo) {
                    tr!(m.apply_annotation(&p.annots[*a as usize]));
                }
            }
            Ir::Break => return Err(Halt::Break),
        }
        Ok(next)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::{Config, Overflow};
    use crate::step::{step, Ev};

    /// Small deterministic PRNG so the test needs no extra crates.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn pick(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    const ANNOTS: [&str; 12] = [
        "{nowrap}",
        "{wrap}",
        "{mark A}",
        "{mark B=p+1}",
        "{p>=A}",
        "{c<200}",
        "{@A+1<250 B-A<9}",
        "{(c=0)+(@+1=0)<=1}",
        "{A%3!=2 x<100}",
        "{@0:+2<240}",
        "{mark A=B-1 mark B}",
        "{last!=7 read<=3}",
    ];

    fn gen_prog(r: &mut Rng, depth: u32, len: u32, annot: bool) -> String {
        let mut s = String::new();
        for _ in 0..len {
            if annot && r.pick(5) == 0 {
                s.push_str(ANNOTS[r.pick(ANNOTS.len() as u64) as usize]);
                continue;
            }
            match r.pick(if depth < 3 { 9 } else { 8 }) {
                0 | 1 => s.push('+'),
                2 => s.push('-'),
                3 | 4 => s.push('>'),
                5 => s.push('<'),
                6 => s.push(','),
                7 => s.push('.'),
                _ => {
                    s.push('[');
                    let n = 1 + r.pick(6) as u32;
                    s.push_str(&gen_prog(r, depth + 1, n, annot));
                    s.push(']');
                }
            }
        }
        s
    }

    fn run_slow(p: &Program, m: &mut Machine) -> Result<(), Fault> {
        let mut pc = 0;
        loop {
            if m.steps >= 200_000 {
                return Err(Fault::StepLimit { limit: 200_000 });
            }
            if let Ev::Done = step(p, m, &mut pc)? {
                return Ok(());
            }
        }
    }

    fn slow_pc(p: &Program, input: &[u8], cfg: &Config) -> Option<usize> {
        let mut m = Machine::new(cfg.clone(), input.to_vec());
        m.names = p.names();
        let mut pc = 0;
        loop {
            match step(p, &mut m, &mut pc) {
                Err(_) => return Some(pc),
                Ok(Ev::Done) => return None,
                _ => {}
            }
        }
    }

    /// The optimized interpreter must end in the same state, with the same
    /// step count, as the plain one.
    #[test]
    fn fast_matches_step_interpreter() {
        let mut r = Rng(0x9e3779b97f4a7c15);
        let mut compared = 0;
        // BFDEV_FUZZ=200000 cargo test --release fast_matches for a longer run.
        let total: usize = std::env::var("BFDEV_FUZZ").ok().and_then(|v| v.parse().ok()).unwrap_or(4000);
        for i in 0..total {
            let n = 4 + r.pick(20) as u32;
            // Every fourth program also has annotations (with a layout name x).
            let annot = i % 4 == 3;
            let src = gen_prog(&mut r, 0, n, annot);
            let src = if annot { format!("{{layout x=1}}{src}") } else { src };
            let p = Program::parse("fuzz", &src);
            let cfg = Config {
                cells: [8, 16][i % 2],
                overflow: if i % 3 == 0 { Overflow::Error } else { Overflow::Wrap },
                negative: i % 5 == 0,
                timeout: None,
                ..Config::default()
            };
            let input: Vec<u8> = (0..r.pick(4)).map(|_| r.pick(256) as u8).collect();
            let mut a = Machine::new(cfg.clone(), input.clone());
            a.names = p.names();
            let slow = run_slow(&p, &mut a);
            if matches!(slow, Err(Fault::StepLimit { .. })) {
                continue;
            }
            let mut b = Machine::new(Config { max_steps: Some(10_000_000), ..cfg.clone() }, input.clone());
            b.names = p.names();
            let ir = compile(&p, cfg.overflow == Overflow::Wrap, cfg.negative, &HashSet::new());
            let mut ex = Exec::new(ir, None, false);
            let fast = ex.run::<false>(&mut b, &p, false, false);
            match (&slow, &fast) {
                (Ok(()), Halt::End) => {
                    assert_eq!(a.steps, b.steps, "steps differ for {src}");
                    assert_eq!(a.out, b.out, "output differs for {src}");
                    assert_eq!(a.ptr(), b.ptr(), "ptr differs for {src}");
                    let sorted = |m: &Machine| {
                        let mut v: Vec<(String, i64)> = m.marks.iter().map(|(k, v)| (k.clone(), *v)).collect();
                        v.sort();
                        v
                    };
                    assert_eq!(sorted(&a), sorted(&b), "marks differ for {src}");
                    assert_eq!(a.last_mark_name(), b.last_mark_name(), "last mark differs for {src}");
                    let (lo, hi) = (-(a.org.max(b.org) as i64), 64);
                    for c in lo..hi {
                        assert_eq!(a.at(c), b.at(c), "cell {c} differs for {src}");
                    }
                    compared += 1;
                }
                (Err(fa), Halt::Fault(fb)) => {
                    assert_eq!(fa, fb, "fault differs for {src}");
                    assert_eq!(slow_pc(&p, &input, &cfg), ex.pc(), "fault location differs for {src}");
                    assert_eq!(a.ptr(), b.ptr(), "fault ptr differs for {src}");
                    assert_eq!(a.steps, b.steps, "fault steps differ for {src}");
                }
                _ => panic!("outcome differs for {src}: slow={slow:?}"),
            }
        }
        assert!(compared > total / 4, "only {compared} programs compared");
    }
}
