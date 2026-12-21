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
    Move(i64),
    Out,
    In,
    /// `[`: index of the matching Close in the IR.
    Open(u32),
    /// `]`: index of the matching Open in the IR.
    Close(u32),
    /// A loop whose body only adds to fixed offsets and changes the loop cell by `step` (±1).
    Mul { step: i64, targets: Vec<(i64, i64)>, lo: i64, hi: i64, body: u32 },
    /// `[>]`, `[<<]`, ...: move by `stride` until a zero cell.
    Scan { stride: i64, body: u32 },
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
            OpKind::Cmd(c @ (Cmd::Inc | Cmd::Dec | Cmd::Left | Cmd::Right)) => {
                let is_move = matches!(c, Cmd::Left | Cmd::Right);
                let mixed_ok = if is_move { negative } else { wrap };
                let mut d = 0i64;
                let mut j = i;
                while j < ops.len() && (j == i || !barriers.contains(&j)) {
                    let OpKind::Cmd(k) = ops[j].kind else { break };
                    let delta = match (is_move, k) {
                        (false, Cmd::Inc) | (true, Cmd::Right) => 1,
                        (false, Cmd::Dec) | (true, Cmd::Left) => -1,
                        _ => break,
                    };
                    if !mixed_ok && k != c {
                        break;
                    }
                    d += delta;
                    j += 1;
                }
                let ir = if is_move { Ir::Move(d) } else { Ir::Add(d) };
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
                if let Some(ir) = try_optimize(p, i, close, wrap, barriers) {
                    out.push(IrOp { ir, src: i as u32, n: (close - i + 1) as u32 });
                    i = close + 1;
                } else {
                    stack.push(out.len());
                    out.push(IrOp { ir: Ir::Open(0), src: i as u32, n: 1 });
                    i += 1;
                }
            }
            OpKind::Cmd(Cmd::Close) => {
                let o = stack.pop().expect("brackets are matched");
                let here = out.len();
                out.push(IrOp { ir: Ir::Close(o as u32), src: i as u32, n: 1 });
                out[o].ir = Ir::Open(here as u32);
                i += 1;
            }
        }
    }
    out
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
        if barriers.contains(&j) {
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
            return Some(Ir::Mul { step, targets, lo, hi, body });
        }
        None
    } else if deltas.values().all(|d| *d == 0) && lo == off.min(0) && hi == off.max(0) {
        // Only monotonic bodies, so intermediate positions never pass the end points.
        Some(Ir::Scan { stride: off, body })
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
        }
    }

    /// Index into `Program::ops` of the op about to run, or None at the end.
    pub fn pc(&self) -> Option<usize> {
        self.fault_pc.or_else(|| self.ir.get(self.ip).map(|o| o.src as usize))
    }

    /// Run until the end, a fault, or a stop. `resume` skips a Break/Marker we stopped at.
    pub fn run<const PROF: bool>(&mut self, m: &mut Machine, p: &Program, stop_markers: bool, resume: bool) -> Halt {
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
        macro_rules! tr {
            ($e:expr) => {
                match $e {
                    Ok(v) => v,
                    Err(f) => bail!(Halt::Fault(f)),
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
                        bail!(Halt::Fault(f2))
                    }
                }
            };
        }
        self.fault_pc = None;
        let len = self.ir.len();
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
            match &op.ir {
                Ir::Add(d) => {
                    rp!(m.add(*d), op.src, op.n);
                    m.steps += op.n as u64;
                    ip += 1;
                }
                Ir::Move(d) => {
                    rp!(m.move_by(*d), op.src, op.n);
                    m.steps += op.n as u64;
                    ip += 1;
                }
                Ir::Out => {
                    tr!(m.write());
                    m.steps += 1;
                    ip += 1;
                }
                Ir::In => {
                    m.read();
                    m.steps += 1;
                    ip += 1;
                }
                Ir::Open(t) => {
                    m.steps += 1;
                    ip = if m.cell() == 0 { *t as usize + 1 } else { ip + 1 };
                }
                Ir::Close(t) => {
                    m.steps += 1;
                    ip = if m.cell() != 0 { *t as usize + 1 } else { ip + 1 };
                }
                Ir::Mul { step, targets, lo, hi, body } => {
                    let v = m.cell();
                    if v != 0 {
                        let k = if *step == -1 { v as i64 } else { m.max as i64 + 1 - v as i64 };
                        rp!(m.ensure(*lo, *hi), op.src, op.n);
                        self.scratch.clear();
                        for (o, mul) in targets {
                            let v = rp!(m.peek_add(*o, k * mul), op.src, op.n);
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
                    ip += 1;
                }
                Ir::Scan { stride, body } => {
                    let mut k = 0u64;
                    let start = m.ptr();
                    while m.cell() != 0 {
                        if let Err(f) = m.move_by(*stride) {
                            m.place(start);
                            rp!(Err::<(), Fault>(f), op.src, op.n);
                        }
                        k += 1;
                    }
                    m.steps += 1 + k * (*body as u64 + 1);
                    if PROF {
                        self.iters[cur] += k;
                    }
                    ip += 1;
                }
                Ir::Marker => {
                    if stop_markers {
                        bail!(Halt::Marker);
                    }
                    ip += 1;
                }
                Ir::Assert(a) => {
                    if m.cfg.asserts {
                        tr!(m.check_assert(&p.annots[*a as usize]));
                    }
                    ip += 1;
                }
                Ir::Break => bail!(Halt::Break),
            }
            if PROF {
                self.counts[cur] += 1;
                self.steps[cur] += m.steps - before;
            }
        }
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

    fn gen_prog(r: &mut Rng, depth: u32, len: u32) -> String {
        let mut s = String::new();
        for _ in 0..len {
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
                    s.push_str(&gen_prog(r, depth + 1, n));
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
        for i in 0..4000 {
            let n = 4 + r.pick(20) as u32;
            let src = gen_prog(&mut r, 0, n);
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
            let slow = run_slow(&p, &mut a);
            if matches!(slow, Err(Fault::StepLimit { .. })) {
                continue;
            }
            let mut b = Machine::new(Config { max_steps: Some(10_000_000), ..cfg.clone() }, input.clone());
            let ir = compile(&p, cfg.overflow == Overflow::Wrap, cfg.negative, &HashSet::new());
            let mut ex = Exec::new(ir, None, false);
            let fast = ex.run::<false>(&mut b, &p, false, false);
            match (&slow, &fast) {
                (Ok(()), Halt::End) => {
                    assert_eq!(a.steps, b.steps, "steps differ for {src}");
                    assert_eq!(a.out, b.out, "output differs for {src}");
                    assert_eq!(a.ptr(), b.ptr(), "ptr differs for {src}");
                    let (lo, hi) = (-(a.org.max(b.org) as i64), 64);
                    for c in lo..hi {
                        assert_eq!(a.at(c), b.at(c), "cell {c} differs for {src}");
                    }
                    compared += 1;
                }
                (Err(fa), Halt::Fault(fb)) => {
                    assert_eq!(fa.kind(), fb.kind(), "fault differs for {src}: {fa:?} vs {fb:?}");
                    assert_eq!(slow_pc(&p, &input, &cfg), ex.pc(), "fault location differs for {src}");
                    assert_eq!(a.ptr(), b.ptr(), "fault ptr differs for {src}");
                    assert_eq!(a.steps, b.steps, "fault steps differ for {src}");
                }
                _ => panic!("outcome differs for {src}: slow={slow:?}"),
            }
        }
        assert!(compared > 1000, "only {compared} programs compared");
    }
}
