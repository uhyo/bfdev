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
    let o = bfdev(&["run", "examples/hello/hello.bf"]);
    assert_eq!(o.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "Hello World!\n");
}

#[test]
fn run_json_reports_status_and_steps() {
    let (v, code) = json(&["run", "examples/rev/rev.bf", "-i", "abc"]);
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
    let o = bfdev(&["--json", "trace", "examples/rev/rev.bf", "-i", "ab", "--limit", "3"]);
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
    let o = bfdev(&["strip", "examples/rev/rev.bf"]);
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
    let (v, _) = json(&["annotate", "examples/rev/rev.bf"]);
    let lines = v["lines"].as_array().unwrap();
    assert_eq!(lines[3]["start"], "0"); // `>,[>,]`
    assert_eq!(lines[3]["end"], Value::Null);
    assert_eq!(lines[4]["start"], Value::Null); // after an unbalanced loop
}

#[test]
fn marks_and_relative_cells_in_assertions() {
    // a frame that moves right by one each iteration; @F+1 is checked relative to the mark
    let f = temp("frame.bf", "+++[{mark F}>[-]<[->+<]>-{p=F+1 @F=0}]\n{@+0=0}");
    let (v, code) = json(&["run", &f]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["state"]["marks"]["F"], 2);
    let bad = temp("frame-bad.bf", "+[{mark F}>{p=F+2}]");
    let (v, code) = json(&["run", &bad]);
    assert_eq!(code, 1);
    assert_eq!(v["error"]["kind"], "assert_failed");
    let (v, code) = json(&["check", &bad]);
    assert_eq!(code, 5, "{v}");
    assert_eq!(v["diagnostics"][0]["code"], "pointer-mismatch");
}

#[test]
fn layout_names_show_in_dumps_and_conditions() {
    let f = temp("names.bf", "{layout F: acc=0 tmp=+1}\n{mark F}+++++[->+<]#\n>{p=F+1 tmp=5}");
    let (v, _) = json(&["debug", &f]);
    let s = &v["stops"][0];
    assert_eq!(s["reason"], "marker");
    assert_eq!(s["names"][1]["name"], "tmp");
    assert_eq!(s["names"][1]["value"], 5);
    let (v, _) = json(&["debug", &f, "--no-markers", "--when", "tmp>=3"]);
    assert_eq!(v["stops"][0]["names"][1]["value"], 3);
}

#[test]
fn break_by_comment_text() {
    let (v, code) = json(&["debug", "examples/decimal/decimal.bf", "-i", "*", "--break", "if hundreds"]);
    assert_eq!(code, 0);
    assert_eq!(v["stops"][0]["at"]["line"], 17);
    let o = bfdev(&["debug", "examples/decimal/decimal.bf", "--break", "no such comment"]);
    assert_eq!(o.status.code(), Some(2));
}

#[test]
fn non_utf8_output_is_escaped() {
    let f = temp("ff.bf", "-.");
    let (v, _) = json(&["run", &f]);
    assert_eq!(v["output"], "\\xff");
    let t = temp("ff.bftest.toml", &format!("[[case]]\nprogram = \"{f}\"\noutput_bytes = [255]\n"));
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 0, "{v}");
}

#[test]
fn test_files_with_io_files_and_strict_tape() {
    let dir = std::path::Path::new(&temp("x", "")).parent().unwrap().to_path_buf();
    std::fs::write(dir.join("in.txt"), "hello").unwrap();
    std::fs::write(dir.join("out.txt"), "olleh").unwrap();
    let rev = std::fs::canonicalize("examples/rev/rev.bf").unwrap();
    let t = temp(
        "io.bftest.toml",
        &format!(
            "[[case]]\nprogram = \"{}\"\ninput_file = \"in.txt\"\noutput_file = \"out.txt\"\n\n\
             [[case]]\nname = \"strict\"\ncode = \"+>++\"\nexpect_tape = [1]\nrest_zero = true\n\n\
             [[case]]\nname = \"empty\"\ncode = \"+\"\n",
            rev.display()
        ),
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 4);
    let cases = v["cases"].as_array().unwrap();
    assert_eq!(cases[0]["ok"], true, "{v}");
    assert_eq!(cases[1]["ok"], false);
    assert!(cases[1]["failures"][0]["detail"].as_str().unwrap().contains("@0..@1"));
    assert_eq!(cases[2]["ok"], false);
    assert!(cases[2]["failures"][0]["detail"].as_str().unwrap().contains("checks nothing"));
}

#[test]
fn annotate_handles_closed_pipe() {
    use std::process::Stdio;
    let mut child = Command::new(env!("CARGO_BIN_EXE_bfdev"))
        .args(["annotate", "examples/decimal/decimal.bf"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    drop(child.stdout.take());
    let out = child.wait_with_output().unwrap();
    assert!(!String::from_utf8_lossy(&out.stderr).contains("panicked"));
}

#[test]
fn arithmetic_in_assertions_and_conditions() {
    let f = temp(
        "arith.bf",
        "{layout op=0 cl=1 sum=2}\n+>>+++<<{op + cl <= 1, sum = 3*(op+cl+2)-6, @0*10+@2 = 13}\n>+{op+cl<=1}",
    );
    let (v, code) = json(&["run", &f]);
    assert_eq!(code, 1, "{v}");
    assert_eq!(v["state"]["at"]["line"], 3);
    let note = v["error"]["note"].as_str().unwrap();
    assert!(note.contains("left side is 2") && note.contains("op(@0)=1") && note.contains("cl(@1)=1"), "{note}");
    let (v, _) = json(&["debug", &f, "--no-asserts", "--when", "op + cl >= 2"]);
    assert_eq!(v["stops"][0]["reason"], "condition");
    assert_eq!(v["stops"][0]["at"]["line"], 3);
    let bad = temp("arith-bad.bf", "{p = (1}");
    let (v, code) = json(&["check", &bad]);
    assert_eq!(code, 5);
    assert_eq!(v["diagnostics"][0]["code"], "bad-annotation");
}

#[test]
fn region_tests_run_part_of_a_program() {
    let prog = temp(
        "region.bf",
        "{layout F: a=0 b=+1}\n,                    // read\n[->+<]               // move a to b\n{mark G}{p=G}\n>.                   // print b\n",
    );
    let t = temp(
        "region.bftest.toml",
        &format!(
            r#"program = "{prog}"
[[case]]
name = "move only"
from = "move a to b"
until = "print b"
marks = {{ F = 3 }}
ptr = 3
tape_at = {{ a = 7, "F+1" = 2 }}
expect_at = {{ b = 9, "3" = 0 }}
expect_ptr = 3

[[case]]
name = "ambiguous text"
from = "b"
expect_ptr = 0

[[case]]
name = "line numbers"
from = 3
until = "{{mark G}}"
tape = [5]
expect_at = {{ "1" = 5 }}
"#
        ),
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 4, "{v}");
    let cases = v["cases"].as_array().unwrap();
    assert_eq!(cases[0]["ok"], true, "{v}");
    assert!(cases[1]["failures"][0]["detail"].as_str().unwrap().contains("is on 3 lines"), "{v}");
    assert_eq!(cases[2]["ok"], true, "{v}");
}

#[test]
fn expect_at_reports_named_cells() {
    let t = temp(
        "at.bftest.toml",
        r#"[[case]]
code = "{layout x=2} >>+++"
expect_at = { x = 4 }
"#,
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 4);
    let f = &v["cases"][0]["failures"][0];
    assert_eq!(f["expected"], "x(@2)=4");
    assert_eq!(f["actual"], "x(@2)=3");
}

#[test]
fn debug_says_when_a_breakpoint_is_never_reached() {
    let f = temp("never.bf", "+[-]\n>[\n+ // skipped\n]\n");
    let o = bfdev(&["debug", &f, "--break", "skipped"]);
    let text = String::from_utf8_lossy(&o.stdout);
    assert!(text.contains("never reached --break skipped"), "{text}");
    let o = bfdev(&["debug", &f, "--when", "c=5"]);
    assert!(String::from_utf8_lossy(&o.stdout).contains("--when c=5 never became true"));
}

#[test]
fn dumps_show_input_and_the_latest_frame() {
    let f = temp(
        "frames.bf",
        "{layout A: x=0}\n{layout B: y=0}\n,>,{mark A}>{mark B}#\n",
    );
    let o = bfdev(&["debug", &f, "-i", "ab"]);
    let text = String::from_utf8_lossy(&o.stdout);
    assert!(text.contains("input: 2 of 2 bytes read, last byte read \"b\""), "{text}");
    assert!(text.contains("names [frame B]: y(@2)=0 (+1 of other marks: --all-names)"), "{text}");
    let o = bfdev(&["debug", &f, "-i", "ab", "--all-names"]);
    assert!(String::from_utf8_lossy(&o.stdout).contains("names: x(@1)=98 y(@2)=0"));
}

#[test]
fn strip_notes_dropped_config() {
    let f = temp("cfg.bf", "{config cells=16}+.");
    let o = bfdev(&["strip", &f]);
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "+.");
    assert!(String::from_utf8_lossy(&o.stderr).contains("cells=16"));
}

#[test]
fn repeat_counts_expand_to_commands() {
    let f = temp("rep.bf", "+*65.>*3{p=3}<*2-*2");
    let o = bfdev(&["run", &f]);
    assert_eq!(String::from_utf8_lossy(&o.stdout), "A");
    let o = bfdev(&["strip", &f]);
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), format!("{}.>>><<--", "+".repeat(65)));
    let (v, code) = json(&["check", &temp("rep2.bf", "[*3]>*0")]);
    assert_eq!(code, 5);
    assert_eq!(v["diagnostics"][0]["code"], "bad-repeat");
    assert_eq!(v["diagnostics"][1]["code"], "bad-repeat");
}

#[test]
fn mark_with_offset_anchors_an_unknown_pointer() {
    let f = temp("anchor.bf", "+[>+<-]\n,[>]\n{mark E=p+3}\n>>>{p=E+1}\n");
    let (v, code) = json(&["check", &f]);
    assert_eq!(code, 5, "{v}");
    assert_eq!(v["diagnostics"][0]["code"], "pointer-mismatch");
}

#[test]
fn expression_and_range_keys_in_tests() {
    let t = temp(
        "keys.bftest.toml",
        r#"[[case]]
code = "{layout F: a=1} ,>,"
marks = { F = 2 }
tape_at = { "F+1:F+3" = 7 }
input = "xy"
expect_read = 2
expect_at = { "0" = 120, "1" = 121, "F*2-1:F+3" = 7 }
rest_zero = true

[[case]]
code = "+>++"
expect_at = { "0" = 1 }
rest_zero = true
"#,
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 4, "{v}");
    let cases = v["cases"].as_array().unwrap();
    assert_eq!(cases[0]["ok"], true, "{v}");
    assert_eq!(cases[1]["failures"][0]["expected"], "@1=0");
}

#[test]
fn qualified_layout_names() {
    // Two layouts share the field name m; K.cy applies F's offset for cy at mark K.
    let f = temp(
        "qual.bf",
        "{layout F: m=0 cy=1}\n{layout K: m=-2 d=3}\n+>++{mark F}>>>+++{mark K}<<<\n{F.m=2 K.m=0 @K.m+1=0 K.cy=0 @K.d-3=3}\n",
    );
    let (v, code) = json(&["run", &f]);
    assert_eq!(code, 0, "{v}");
    let amb = temp("amb.bf", "{layout F: m=0}{layout K: m=1}{mark F}{mark K}{m=0}");
    let (v, code) = json(&["check", &amb]);
    assert_eq!(code, 5);
    assert!(v["diagnostics"][0]["message"].as_str().unwrap().contains("F.m, K.m"), "{v}");
    let t = temp(
        "qual.bftest.toml",
        &format!("[[case]]\nprogram = \"{f}\"\nexpect_at = {{ \"K.d\" = 0, \"F.cy\" = 0, \"F.m\" = 2 }}\n"),
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 0, "{v}");
}

#[test]
fn nowrap_regions_fault_instead_of_wrapping() {
    // Inside the loop body {nowrap} is in force; after the loop, + wraps again.
    let f = temp("nowrap.bf", "+*255>+[<{nowrap}->-]<+++.\n");
    let o = bfdev(&["run", &f]);
    assert_eq!(o.status.code(), Some(0), "{}", String::from_utf8_lossy(&o.stdout));
    assert_eq!(o.stdout, vec![1u8]);
    let g = temp("nowrap2.bf", "+*250{nowrap}+*10\n");
    let (v, code) = json(&["run", &g]);
    assert_eq!(code, 1);
    assert_eq!(v["error"]["kind"], "overflow");
    assert_eq!(v["state"]["at"]["col"], 14);
    assert_eq!(v["steps"], 255);
}

#[test]
fn if_zero_idiom_is_tracked() {
    // >+<[>-]>[- ... >]<< runs its body at most once and ends where it began.
    let ok = temp("if.bf", ",>>+<[>-]>[-<<<+>>>>]<<{p=1}\n");
    let (v, code) = json(&["check", &ok]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["diagnostics"].as_array().map(|a| a.len()), Some(0), "{v}");
    let bad = temp("if2.bf", ",>>+<[>-]>[-<<<+>>>>]<<{p=2}\n");
    let (v, code) = json(&["check", &bad]);
    assert_eq!(code, 5);
    assert_eq!(v["diagnostics"][0]["code"], "pointer-mismatch");
}
