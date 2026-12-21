//! End-to-end tests of the bfdev command line.

use serde_json::Value;
use std::io::Write;
use std::process::{Command, Output};

fn bfdev(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bfdev")).args(args).output().expect("run bfdev")
}

fn json(args: &[&str]) -> (Value, i32) {
    let mut a = vec!["--json"];
    a.extend_from_slice(args);
    let o = bfdev(&a);
    let text = String::from_utf8_lossy(&o.stdout);
    let v: Value = serde_json::from_str(text.lines().last().unwrap_or("")).unwrap_or_else(|e| panic!("bad JSON ({e}): {text}"));
    (v, o.status.code().unwrap())
}

fn temp(name: &str, src: &str) -> String {
    let dir = std::env::temp_dir().join(format!("bfdev-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::File::create(&p).unwrap().write_all(src.as_bytes()).unwrap();
    p.display().to_string()
}

#[test]
fn run_prints_program_output() {
    let o = bfdev(&["run", "examples/hello.bf"]);
    assert_eq!(o.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "Hello World!\n");
}

#[test]
fn run_json_reports_status_and_steps() {
    let (v, code) = json(&["run", "examples/rev.bf", "-i", "abc"]);
    assert_eq!(code, 0);
    assert_eq!(v["status"], "halt");
    assert_eq!(v["output"], "cba");
    assert_eq!(v["input_consumed"], 3);
}

#[test]
fn check_reports_bracket_locations() {
    let f = temp("bad.bf", "+[\n>[-]\n");
    let (v, code) = json(&["check", &f]);
    assert_eq!(code, 5);
    let d = &v["diagnostics"][0];
    assert_eq!(d["code"], "unmatched-open");
    assert_eq!((d["line"].as_u64(), d["col"].as_u64()), (Some(1), Some(2)));
}

#[test]
fn runtime_error_has_location_and_state() {
    let f = temp("neg.bf", "+>+\n<<");
    let (v, code) = json(&["run", &f]);
    assert_eq!(code, 1);
    assert_eq!(v["error"]["kind"], "negative_pointer");
    assert_eq!(v["state"]["at"]["line"], 2);
    assert_eq!(v["state"]["at"]["col"], 2);
    assert_eq!(v["state"]["ptr"], 0);
}

#[test]
fn infinite_loop_hits_the_step_limit() {
    let f = temp("inf.bf", "+[>+<]");
    let (v, code) = json(&["run", &f, "--max-steps", "1000"]);
    assert_eq!(code, 3);
    assert_eq!(v["status"], "limit");
    assert_eq!(v["state"]["loops"][0]["line"], 1);
}

#[test]
fn debug_stops_at_breakpoint_and_hit_count() {
    // the `.` on line 2 runs three times; stop at the second
    let f = temp("loop.bf", "+++[\n.-]");
    let (v, code) = json(&["debug", &f, "--break", "2:1", "--hit", "2"]);
    assert_eq!(code, 0);
    let s = &v["stops"][0];
    assert_eq!(s["reason"], "breakpoint");
    assert_eq!(s["cell"], 2);
    assert_eq!(s["output"]["len"], 1);
}

#[test]
fn debug_until_step_is_exact() {
    let (v, _) = json(&["debug", "bench/plain.bf", "--until-step", "12345"]);
    assert_eq!(v["mode"], "step");
    assert_eq!(v["stops"][0]["steps"], 12345);
}

#[test]
fn debug_condition_and_markers() {
    let f = temp("cond.bf", "++++#>+++++\n[-<+>]");
    let (v, _) = json(&["debug", &f, "--when", "@0==7", "--stops", "3"]);
    let reasons: Vec<_> = v["stops"].as_array().unwrap().iter().map(|s| s["reason"].as_str().unwrap().to_string()).collect();
    assert_eq!(reasons, vec!["marker", "condition", "halt"]);
    assert_eq!(v["stops"][1]["tape"]["cells"][0], 7);
}

#[test]
fn trace_emits_json_lines() {
    let o = bfdev(&["--json", "trace", "examples/rev.bf", "-i", "ab", "--limit", "3"]);
    let lines: Vec<Value> = String::from_utf8_lossy(&o.stdout).lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    assert_eq!(lines.len(), 4);
    assert_eq!(lines[1]["op"], ",");
    assert_eq!(lines[1]["cell"], 97);
    assert_eq!(lines[3]["end"], "truncated");
}

#[test]
fn example_tests_pass() {
    let (v, code) = json(&["test", "examples"]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["failed"], 0);
}

#[test]
fn failing_test_is_reported() {
    let f = temp("t.bftest.toml", "[[case]]\nname = \"wrong\"\ncode = \"+++.\"\noutput = \"x\"\n");
    let (v, code) = json(&["test", &f]);
    assert_eq!(code, 4);
    assert_eq!(v["cases"][0]["failures"][0]["what"], "output");
}

#[test]
fn strip_leaves_portable_code() {
    let o = bfdev(&["strip", "examples/rev.bf"]);
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), ">,[>,]<[.<]");
}

#[test]
fn config_pragma_and_flag_override() {
    let f = temp("cells.bf", "{config cells=16}-");
    let (v, _) = json(&["run", &f]);
    assert_eq!(v["state"]["cell"], 65535);
    let (v, _) = json(&["run", &f, "--cells", "8"]);
    assert_eq!(v["state"]["cell"], 255);
}

#[test]
fn annotate_shows_static_pointer() {
    let (v, _) = json(&["annotate", "examples/rev.bf"]);
    let lines = v["lines"].as_array().unwrap();
    assert_eq!(lines[3]["start"], 0); // `>,[>,]`
    assert_eq!(lines[3]["end"], Value::Null);
    assert_eq!(lines[4]["start"], Value::Null); // after an unbalanced loop
}
