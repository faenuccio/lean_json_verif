//! serde_json: `Value` for the generic tasks, derived types for the typed ones. Built three
//! times: as it is, with the feature `float_roundtrip`, which rounds decimals to the nearest number, and with
//! `arbitrary_precision`, which keeps every number as text.
//! See ../README.md for the protocol.

use serde::de::{DeserializeOwned, IgnoredAny};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

#[derive(Serialize, Deserialize)]
struct Record {
    id: u64,
    name: String,
    email: Option<String>,
    active: bool,
    score: f64,
    tags: Vec<String>,
}

#[derive(Serialize, Deserialize)]
struct Canada {
    r#type: String,
    features: Vec<Feature>,
}

#[derive(Serialize, Deserialize)]
struct Feature {
    r#type: String,
    properties: Properties,
    geometry: Geometry,
}

#[derive(Serialize, Deserialize)]
struct Properties {
    name: String,
}

#[derive(Serialize, Deserialize)]
struct Geometry {
    r#type: String,
    coordinates: Vec<Vec<[f64; 2]>>,
}

#[derive(Default)]
struct Digest {
    shape: u64,
    names: u64,
    strings: u64,
    numbers: u64,
}

const PRIME: u64 = 4294967291;

fn hash(text: &str) -> u64 {
    text.bytes().fold(0, |h, byte| (h * 256 + u64::from(byte)) % PRIME) + text.len() as u64
}

impl Digest {
    fn boolean(&mut self, value: bool) {
        self.shape += if value { 3 } else { 2 };
    }
    fn number(&mut self, value: f64) {
        self.shape += 5;
        let bits = value.to_bits() % PRIME;
        self.numbers = self.numbers.wrapping_add(bits.wrapping_mul(bits));
    }
    fn string(&mut self, text: &str) {
        self.shape += 7;
        self.strings = self.strings.wrapping_add(hash(text));
    }
    fn text(&self) -> String {
        format!("{:x}:{:x}:{:x}:{:x}", self.shape, self.names, self.strings, self.numbers)
    }
    fn tree(&mut self, value: &Value) {
        match value {
            Value::Null => self.shape += 1,
            Value::Bool(value) => self.boolean(*value),
            Value::Number(value) => self.number(value.as_f64().unwrap_or(f64::NAN)),
            Value::String(text) => self.string(text),
            Value::Array(elements) => {
                self.shape += 11;
                elements.iter().for_each(|element| self.tree(element));
            }
            Value::Object(members) => {
                self.shape += 13;
                for (name, member) in members {
                    self.names = self.names.wrapping_add(hash(name));
                    self.tree(member);
                }
            }
        }
    }
}

/// What `read-use` does with every value: as little as possible, but enough that it must be there.
#[derive(Default)]
struct Use {
    values: u64,
    names: u64,
    strings: u64,
    numbers: u64,
}

fn touch(text: &str) -> u64 {
    text.as_bytes().last().map_or(0, |last| text.len() as u64 + u64::from(*last))
}

impl Use {
    fn tree(&mut self, value: &Value) {
        self.values += 1;
        match value {
            Value::Null => (),
            Value::Bool(value) => self.numbers = self.numbers.wrapping_add(u64::from(*value)),
            Value::Number(value) => {
                let bits = (value.as_u64())
                    .or_else(|| value.as_i64().map(|integer| integer as u64))
                    .unwrap_or_else(|| value.as_f64().unwrap_or(f64::NAN).to_bits());
                self.numbers = self.numbers.wrapping_add(bits);
            }
            Value::String(text) => self.strings += touch(text),
            Value::Array(elements) => elements.iter().for_each(|element| self.tree(element)),
            Value::Object(members) => {
                for (name, member) in members {
                    self.names += touch(name);
                    self.tree(member);
                }
            }
        }
    }
    /// Without the sum of the numbers, whose meaning depends on the type of number of the library.
    fn text(&self) -> String {
        format!("{:x}:{:x}:{:x}:0", self.values, self.names, self.strings)
    }
}

/// Read every document and use every value.
fn use_all(documents: &[&[u8]]) -> Result<Use, Failure> {
    let mut sum = Use::default();
    for document in documents {
        sum.tree(&parse(document)?);
    }
    Ok(sum)
}

trait Typed: Serialize + DeserializeOwned {
    fn digest(&self, sum: &mut Digest);
}

impl Typed for Record {
    fn digest(&self, sum: &mut Digest) {
        sum.shape += 13;
        sum.number(self.id as f64);
        sum.string(&self.name);
        match &self.email {
            Some(email) => sum.string(email),
            None => sum.shape += 1,
        }
        sum.boolean(self.active);
        sum.number(self.score);
        sum.shape += 11;
        self.tags.iter().for_each(|tag| sum.string(tag));
    }
}

impl Typed for Vec<Record> {
    fn digest(&self, sum: &mut Digest) {
        sum.shape += 11;
        self.iter().for_each(|record| record.digest(sum));
    }
}

impl Typed for Canada {
    fn digest(&self, sum: &mut Digest) {
        for feature in &self.features {
            for coordinate in feature.geometry.coordinates.iter().flatten().flatten() {
                sum.number(*coordinate);
            }
        }
    }
}

type Failure = Box<dyn std::error::Error>;

/// One call on every document gives the size of the output.
type Call<'a> = Box<dyn FnMut() -> Result<usize, Failure> + 'a>;

struct Task<'a> {
    call: Call<'a>,
    digest: Option<Box<dyn Fn() -> Result<String, Failure> + 'a>>,
    output: Option<Box<dyn Fn(usize) -> Result<Vec<u8>, Failure> + 'a>>,
}

/// A task that writes a text for each of `count` documents.
fn writing<'a>(count: usize, write: impl Fn(usize) -> Result<Vec<u8>, Failure> + Clone + 'a) -> Task<'a> {
    let output = write.clone();
    Task {
        call: Box::new(move || {
            let mut size = 0;
            for i in 0..count {
                size += black_box(write(i)?).len();
            }
            Ok(size)
        }),
        digest: None,
        output: Some(Box::new(output)),
    }
}

/// A task that makes a value from each document.
fn reading<'a, T>(
    documents: &'a [&'a [u8]],
    read: impl Fn(&[u8]) -> Result<T, Failure> + Clone + 'a,
    digest: impl Fn(&T, &mut Digest) + 'a,
) -> Task<'a> {
    let again = read.clone();
    Task {
        call: Box::new(move || {
            for document in documents {
                black_box(read(document)?);
            }
            Ok(0)
        }),
        digest: Some(Box::new(move || {
            let mut sum = Digest::default();
            for document in documents {
                digest(&again(document)?, &mut sum);
            }
            Ok(sum.text())
        })),
        output: None,
    }
}

fn parse(document: &[u8]) -> Result<Value, Failure> {
    Ok(serde_json::from_slice(document)?)
}

fn find(document: &[u8], pointer: &str) -> Result<String, Failure> {
    let tree = parse(document)?;
    Ok(tree.pointer(pointer).and_then(Value::as_str).ok_or("no such place")?.to_owned())
}

fn change(document: &[u8], pointer: &str) -> Result<Vec<u8>, Failure> {
    let mut tree = parse(document)?;
    *tree.pointer_mut(pointer).ok_or("no such place")? = Value::from("changed");
    Ok(serde_json::to_vec(&tree)?)
}

fn typed_task<'a, T: Typed + 'a>(task: &str, documents: &'a [&'a [u8]]) -> Result<Task<'a>, Failure> {
    let read = |document: &[u8]| -> Result<T, Failure> { Ok(serde_json::from_slice(document)?) };
    if task == "read-typed" {
        return Ok(reading(documents, read, |value: &T, sum| value.digest(sum)));
    }
    let values = documents.iter().map(|document| read(document)).collect::<Result<Vec<T>, _>>()?;
    let values = std::rc::Rc::new(values);
    Ok(writing(documents.len(), move |i| Ok(serde_json::to_vec(&values[i])?)))
}

fn make_task<'a>(
    task: &str,
    documents: &'a [&'a [u8]],
    schema: &str,
    pointer: &'a str,
) -> Result<Option<Task<'a>>, Failure> {
    let count = documents.len();
    Ok(Some(match (task, schema) {
        ("validate", _) => Task {
            digest: None,
            ..reading(documents, |document| Ok(serde_json::from_slice::<IgnoredAny>(document)?), |_, _| ())
        },
        ("read", _) => reading(documents, parse, |tree, sum| sum.tree(tree)),
        ("read-use", _) => Task {
            call: Box::new(move || {
                black_box(use_all(documents)?);
                Ok(0)
            }),
            digest: Some(Box::new(move || Ok(use_all(documents)?.text()))),
            output: None,
        },
        ("lookup", _) => reading(documents, move |document| find(document, pointer), |text, sum| sum.string(text)),
        ("update", _) => writing(count, move |i| change(documents[i], pointer)),
        ("write" | "write-indented", _) => {
            let trees = documents.iter().map(|document| parse(document)).collect::<Result<Vec<_>, _>>()?;
            let trees = std::rc::Rc::new(trees);
            if task == "write" {
                writing(count, move |i| Ok(serde_json::to_vec(&trees[i])?))
            } else {
                writing(count, move |i| Ok(serde_json::to_vec_pretty(&trees[i])?))
            }
        }
        ("read-typed" | "write-typed", "records") => typed_task::<Vec<Record>>(task, documents)?,
        ("read-typed" | "write-typed", "record") => typed_task::<Record>(task, documents)?,
        ("read-typed" | "write-typed", "canada") => typed_task::<Canada>(task, documents)?,
        _ => return Ok(None),
    }))
}

/// A field of /proc/self/status, in kB.
fn memory(field: &str) -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let line = status.lines().find_map(|line| line.strip_prefix(field));
    line.and_then(|rest| rest.split_whitespace().next()).and_then(|kb| kb.parse().ok()).unwrap_or(0)
}

/// The duration of `calls` calls, in nanoseconds. A rejection is timed like a success.
fn time(call: &mut Call, calls: u64) -> f64 {
    let start = Instant::now();
    for _ in 0..calls {
        let _ = black_box(call());
    }
    start.elapsed().as_nanos() as f64
}

#[derive(Default)]
struct Report {
    status: &'static str,
    note: String,
    batch: u64,
    first: f64,
    times: Vec<f64>,
    written: usize,
    before: u64,
    peak: u64,
    digest: String,
}

fn measure(mut task: Task, mut samples: u64, least: f64, fixed: u64, want_digest: bool, target: &str, count: usize) -> Result<Report, Failure> {
    let mut report = Report { status: "ok", batch: 1, ..Report::default() };
    let _ = std::fs::write("/proc/self/clear_refs", "5"); // start the peak afresh
    report.before = memory("VmRSS:");
    let start = Instant::now();
    let result = black_box((task.call)());
    report.first = start.elapsed().as_nanos() as f64;
    report.peak = memory("VmHWM:");
    match result {
        Ok(size) => report.written = size,
        Err(error) => {
            report.status = "rejected";
            report.note = error.to_string();
        }
    }
    if fixed > 0 {
        report.batch = fixed;
    } else if report.first > 10e9 {
        samples = 0;
    } else if report.first > 2e9 {
        samples = samples.min(3);
    }
    if samples > 0 && least > 0.0 && report.first < least {
        // The first call is slow, so the size of a batch is set from later ones.
        let mut each = report.first;
        for _ in 0..6 {
            report.batch = (least / each.max(1.0)) as u64 + 1;
            let total = time(&mut task.call, report.batch);
            each = total / report.batch as f64;
            if total >= least * 0.8 {
                break;
            }
        }
    }
    for _ in 0..samples {
        report.times.push(time(&mut task.call, report.batch) / report.batch as f64);
    }
    if report.status == "ok" && want_digest && let Some(digest) = task.digest {
        report.digest = digest()?;
    }
    if report.status == "ok" && target != "-" && let Some(output) = task.output {
        let mut text = Vec::new();
        for i in 0..count {
            text.extend(output(i)?);
            text.push(b'\n');
        }
        std::fs::write(target, text)?;
    }
    Ok(report)
}

/// Whether the drivers know what they are asked for. A driver that does not must not answer.
fn known(task: &str, documents: &str, schema: &str) -> bool {
    let typed = matches!(task, "read-typed" | "write-typed");
    (typed || matches!(task, "validate" | "read" | "read-use" | "lookup" | "write" | "write-indented" | "update"))
        && matches!(documents, "one" | "lines")
        && (matches!(schema, "records" | "record" | "canada") || (schema == "-" && !typed))
}

fn main() -> Result<(), Failure> {
    let arguments: Vec<String> = std::env::args().collect();
    let [_, _, name, file, lines, schema, pointer, samples, microseconds, digest, target] = &arguments[..] else {
        return Err("expected 10 arguments, see drivers/README.md".into());
    };
    if !known(name, lines, schema) {
        eprintln!("unknown: task {name}, documents {lines}, schema {schema}");
        std::process::exit(64);
    }
    let content = std::fs::read(file)?;
    let documents: Vec<&[u8]> = if lines == "lines" {
        content.split(|byte| *byte == b'\n').filter(|line| !line.is_empty()).collect()
    } else {
        vec![&content]
    };
    let report = match make_task(name, &documents, schema, pointer) {
        Ok(None) => Report { status: "unsupported", ..Report::default() },
        // A writing task whose input the library does not read.
        Err(error) => Report { status: "rejected", note: format!("input: {error}"), ..Report::default() },
        Ok(Some(task)) => {
            // `xN`: every sample is a batch of N calls.
            let (least, fixed) = match microseconds.strip_prefix('x') {
                Some(calls) => (0.0, calls.parse()?),
                None => (microseconds.parse::<f64>()? * 1000.0, 0),
            };
            measure(task, samples.parse()?, least, fixed, digest == "1", target, documents.len())?
        }
    };
    let mut times = String::new();
    for time in &report.times {
        write!(times, "{}{time:.1}", if times.is_empty() { "" } else { "," })?;
    }
    println!(
        "{{\"task\":\"{name}\",\"status\":\"{}\",\"note\":{},\"batch\":{},\"first_ns\":{:.0},\"samples_ns\":[{times}],\"out_bytes\":{},\"rss_before_kb\":{},\"rss_peak_kb\":{},\"digest\":\"{}\"}}",
        report.status,
        serde_json::to_string(&report.note)?,
        report.batch,
        report.first,
        report.written,
        report.before,
        report.peak,
        report.digest
    );
    Ok(())
}
