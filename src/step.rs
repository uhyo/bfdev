//! Exact single-step interpreter used for tracing and step-precise debugging.

use crate::machine::{Fault, Machine};
use crate::source::{Cmd, OpKind, Program};

pub enum Ev {
    /// A BF command ran (one step).
    Ran,
    /// A `#` marker or an annotation was passed (zero steps).
    Meta,
    /// Program finished.
    Done,
}

/// Execute the op at `pc`. On a fault, `pc` stays at the faulting op.
#[inline]
pub fn step(p: &Program, m: &mut Machine, pc: &mut usize) -> Result<Ev, Fault> {
    let Some(op) = p.ops.get(*pc) else { return Ok(Ev::Done) };
    match op.kind {
        OpKind::Cmd(c) => {
            match c {
                Cmd::Inc if p.is_checked(*pc) => m.add_checked(1)?,
                Cmd::Dec if p.is_checked(*pc) => m.add_checked(-1)?,
                Cmd::Inc => m.add(1)?,
                Cmd::Dec => m.add(-1)?,
                Cmd::Left => m.move_by(-1)?,
                Cmd::Right => m.move_by(1)?,
                Cmd::Out => m.write()?,
                Cmd::In => m.read(),
                Cmd::Open => {
                    if m.cell() == 0 {
                        *pc = p.jump[*pc] as usize;
                    }
                }
                Cmd::Close => {
                    if m.cell() != 0 {
                        *pc = p.jump[*pc] as usize;
                    }
                }
            }
            m.steps += 1;
            *pc += 1;
            Ok(Ev::Ran)
        }
        OpKind::Marker => {
            *pc += 1;
            Ok(Ev::Meta)
        }
        OpKind::Assert(a) => {
            m.apply_annotation(&p.annots[a as usize])?;
            *pc += 1;
            Ok(Ev::Meta)
        }
    }
}
