//! `bfdev test`: run test cases described in `*.bftest.toml` files.

use crate::fast::{compile, Exec, Halt};
use crate::machine::{Config, Machine, Overflow};
use crate::source::Program;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::path::{Path, PathBuf};

#[derive(Deserialize, Default, Clone)]
#[serde(deny_unknown_fields)]
pub struct CfgSpec {
    pub cells: Option<u32>,
    pub overflow: Option<String>,
    pub eof: Option<String>,
    pub negative: Option<String>,
    pub tape_limit: Option<usize>,
    pub max_steps: Option<u64>,
    pub timeout: Option<f64>,
}

impl CfgSpec {
    pub fn apply(&self, cfg: &mut Config) -> Result<(), String> {
        if let Some(v) = self.cells {
            cfg.set("cells", &v.to_string())?;
        }
        if let Some(v) = &self.overflow {
            cfg.set("overflow", v)?;
        }
        if let Some(v) = &self.eof {
            cfg.set("eof", v)?;
        }
        if let Some(v) = &self.negative {
            cfg.set("negative", v)?;
        }
        if let Some(v) = self.tape_limit {
            cfg.tape_limit = v;
        }
        if let Some(v) = self.max_steps {
            cfg.max_steps = Some(v);
        }
        if let Some(v) = self.timeout {
            cfg.set("timeout", &v.to_string())?;
        }
        Ok(())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TestFile {
    /// Program file, relative to the test file.
    pub program: Option<String>,
    pub config: Option<CfgSpec>,
    #[serde(rename = "case", default)]
    pub cases: Vec<Case>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    pub name: Option<String>,
    pub program: Option<String>,
    /// Inline BF code instead of a program file (handy for testing a fragment).
    pub code: Option<String>,
    #[serde(default)]
    pub input: String,
    /// Raw input bytes (used instead of `input`, for bytes TOML strings cannot express).
    pub input_bytes: Option<Vec<u8>>,
    /// Read the input from a file, relative to the test file.
    pub input_file: Option<String>,
    pub output: Option<String>,
    /// Expected output as raw bytes.
    pub output_bytes: Option<Vec<u8>>,
    /// Expected output read from a file, relative to the test file.
    pub output_file: Option<String>,
    pub tape: Option<Vec<u32>>,
    pub ptr: Option<i64>,
    /// Expected cells from @0 on. Cells after the list are not checked unless `rest_zero` is set.
    pub expect_tape: Option<Vec<u32>>,
    /// With `expect_tape`: also require every cell after the list to be 0.
    #[serde(default)]
    pub rest_zero: bool,
    pub expect_ptr: Option<i64>,
    /// Expected fault kind, e.g. "negative_pointer" or "assert_failed".
    pub expect_error: Option<String>,
    pub config: Option<CfgSpec>,
}

#[derive(Serialize)]
pub struct Failure {
    pub what: String,
    pub expected: String,
    pub actual: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

#[derive(Serialize)]
pub struct CaseResult {
    pub file: String,
    pub name: String,
    pub ok: bool,
    pub steps: u64,
    pub ms: u64,
    pub failures: Vec<Failure>,
}

pub fn collect(paths: &[PathBuf]) -> Vec<PathBuf> {
    fn walk(p: &Path, out: &mut Vec<PathBuf>) {
        if p.is_dir() {
            let mut entries: Vec<_> = std::fs::read_dir(p).into_iter().flatten().flatten().map(|e| e.path()).collect();
            entries.sort();
            for e in entries {
                walk(&e, out);
            }
        } else if p.to_string_lossy().ends_with(".bftest.toml") {
            out.push(p.to_path_buf());
        }
    }
    let mut out = Vec::new();
    for p in paths {
        if p.is_file() {
            out.push(p.clone());
        } else {
            walk(p, &mut out);
        }
    }
    out
}

fn show(b: &[u8]) -> String {
    format!("\"{}\"", crate::snapshot::escape_bytes(b))
}

pub fn run_file(path: &Path, filter: Option<&str>) -> Vec<CaseResult> {
    let fname = path.display().to_string();
    let err = |name: &str, msg: String| CaseResult {
        file: fname.clone(),
        name: name.to_string(),
        ok: false,
        steps: 0,
        ms: 0,
        failures: vec![Failure { what: "setup".into(), expected: String::new(), actual: String::new(), detail: Some(msg) }],
    };
    let text = match std::fs::read_to_string(path) {
        Ok(t) => t,
        Err(e) => return vec![err("(file)", format!("cannot read: {e}"))],
    };
    let tf: TestFile = match toml::from_str(&text) {
        Ok(t) => t,
        Err(e) => return vec![err("(file)", format!("bad test file: {e}"))],
    };
    let dir = path.parent().unwrap_or(Path::new("."));
    let mut results = Vec::new();
    for (ci, case) in tf.cases.iter().enumerate() {
        let name = case.name.clone().unwrap_or_else(|| format!("case {}", ci + 1));
        if let Some(f) = filter {
            if !name.contains(f) {
                continue;
            }
        }
        let (pname, src) = if let Some(code) = &case.code {
            ("(inline)".to_string(), code.clone())
        } else if let Some(prog) = case.program.as_ref().or(tf.program.as_ref()) {
            let pp = dir.join(prog);
            match std::fs::read_to_string(&pp) {
                Ok(s) => (pp.display().to_string(), s),
                Err(e) => {
                    results.push(err(&name, format!("cannot read program {}: {e}", pp.display())));
                    continue;
                }
            }
        } else {
            results.push(err(&name, "case has neither `code` nor `program`".into()));
            continue;
        };
        let p = Program::parse(&pname, &src);
        if p.has_errors() {
            let d = p.diags.iter().find(|d| d.severity == crate::source::Severity::Error).unwrap();
            results.push(err(&name, format!("{}:{}:{}: {}", pname, d.line, d.col, d.message)));
            continue;
        }
        let mut cfg = Config::default();
        let mut setup = || -> Result<(), String> {
            for (k, v, _) in &p.pragmas {
                cfg.set(k, v)?;
            }
            if let Some(c) = &tf.config {
                c.apply(&mut cfg)?;
            }
            if let Some(c) = &case.config {
                c.apply(&mut cfg)?;
            }
            Ok(())
        };
        if let Err(e) = setup() {
            results.push(err(&name, e));
            continue;
        }
        let read = |f: &str| std::fs::read(dir.join(f)).map_err(|e| format!("cannot read {}: {e}", dir.join(f).display()));
        let input = match (&case.input_file, &case.input_bytes) {
            (Some(f), _) => match read(f) {
                Ok(b) => b,
                Err(e) => {
                    results.push(err(&name, e));
                    continue;
                }
            },
            (None, Some(b)) => b.clone(),
            (None, None) => case.input.as_bytes().to_vec(),
        };
        let expected_out: Option<Vec<u8>> = match (&case.output_file, &case.output_bytes, &case.output) {
            (Some(f), _, _) => match read(f) {
                Ok(b) => Some(b),
                Err(e) => {
                    results.push(err(&name, e));
                    continue;
                }
            },
            (None, Some(b), _) => Some(b.clone()),
            (None, None, Some(s)) => Some(s.as_bytes().to_vec()),
            _ => None,
        };
        if expected_out.is_none() && case.expect_tape.is_none() && case.expect_ptr.is_none() && case.expect_error.is_none() {
            results.push(err(&name, "the case checks nothing: add output, output_bytes, output_file, expect_tape, expect_ptr or expect_error".into()));
            continue;
        }
        let started = std::time::Instant::now();
        let mut m = Machine::new(cfg, input);
        m.names = p.names();
        if let Err(e) = m.set_initial(case.tape.as_deref().unwrap_or(&[]), case.ptr.unwrap_or(0)) {
            results.push(err(&name, e));
            continue;
        }
        let ir = compile(&p, m.cfg.overflow == Overflow::Wrap, m.cfg.negative, &HashSet::new());
        let mut ex = Exec::new(ir, m.cfg.timeout, false);
        let halt = ex.run::<false>(&mut m, &p, false, false);
        let mut failures = Vec::new();
        let fault = match halt {
            Halt::Fault(f) => Some(f),
            _ => None,
        };
        match (&fault, &case.expect_error) {
            (None, None) => {}
            (Some(f), Some(e)) if f.kind() == e => {}
            (Some(f), _) => {
                let at = ex.pc().map(|i| format!(" at {}:{}", p.ops[i].pos.line, p.ops[i].pos.col)).unwrap_or_default();
                failures.push(Failure {
                    what: "error".into(),
                    expected: case.expect_error.clone().unwrap_or_else(|| "no error".into()),
                    actual: f.kind().into(),
                    detail: Some(format!("{}{}", f.message(), at)),
                })
            }
            (None, Some(e)) => failures.push(Failure { what: "error".into(), expected: e.clone(), actual: "no error".into(), detail: None }),
        }
        if let Some(exp) = &expected_out {
            if exp.as_slice() != m.out.as_slice() {
                let first = exp.iter().zip(m.out.iter()).position(|(a, b)| a != b).unwrap_or(exp.len().min(m.out.len()));
                failures.push(Failure {
                    what: "output".into(),
                    expected: show(exp),
                    actual: show(&m.out),
                    detail: Some(format!("first difference at byte {first}")),
                });
            }
        }
        if let Some(exp) = &case.expect_tape {
            let extent = m.nonzero_extent();
            let hi = extent.map(|(_, h)| h).unwrap_or(-1).max(exp.len() as i64 - 1);
            let shown: Vec<u32> = (0..=hi).map(|i| m.at(i)).collect();
            let prefix_ok = shown.iter().take(exp.len()).eq(exp.iter());
            let rest_ok = !case.rest_zero || shown.iter().skip(exp.len()).all(|v| *v == 0);
            if !prefix_ok || !rest_ok {
                let first = (0..shown.len()).find(|&i| exp.get(i).copied().unwrap_or(0) != shown[i]).unwrap_or(0);
                let span = extent.map(|(a, b)| format!("; non-zero cells span @{a}..@{b}")).unwrap_or_default();
                failures.push(Failure {
                    what: "tape".into(),
                    expected: format!("{exp:?}{}", if case.rest_zero { " then zeros" } else { "" }),
                    actual: format!("{shown:?}"),
                    detail: Some(format!("first difference at @{first}{span}")),
                });
            }
        }
        if let Some(exp) = case.expect_ptr {
            if m.ptr() != exp {
                failures.push(Failure { what: "ptr".into(), expected: exp.to_string(), actual: m.ptr().to_string(), detail: None });
            }
        }
        let ms = started.elapsed().as_millis() as u64;
        results.push(CaseResult { file: fname.clone(), name, ok: failures.is_empty(), steps: m.steps, ms, failures });
    }
    results
}
