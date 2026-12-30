//! serde_json: `Value` for the generic tasks, derived types for the typed ones. Built three
//! times: as it is, with the feature `float_roundtrip`, which rounds decimals to the nearest number, and with
//! `arbitrary_precision`, which keeps every number as text.
//! See ../README.md for the protocol.

use serde::de::{DeserializeOwned, IgnoredAny};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Barrier, Mutex};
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

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Address {
    street: String,
    city: String,
    postcode: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    region: Option<String>,
    country: String,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Customer {
    id: u64,
    name: String,
    email: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    phone: Option<String>,
    address: Address,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Item {
    sku: String,
    title: String,
    quantity: u64,
    unit_price: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    discount: Option<f64>,
    note: Option<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Order {
    id: u64,
    created_at: String,
    status: String,
    customer: Customer,
    #[serde(skip_serializing_if = "Option::is_none")]
    shipping_address: Option<Address>,
    items: Vec<Item>,
    total: f64,
    coupon: Option<String>,
    gift: bool,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Product {
    id: u64,
    sku: String,
    title: String,
    subtitle: String,
    description: String,
    brand: String,
    category: String,
    barcode: String,
    color: String,
    price: f64,
    cost: f64,
    tax_rate: f64,
    weight: f64,
    width: f64,
    height: f64,
    rating: f64,
    review_count: u64,
    stock: i64,
    reserved: u64,
    supplier_id: u64,
    active: bool,
    featured: bool,
    tags: Vec<String>,
    created_at: String,
    updated_at: String,
}

#[derive(Serialize, Deserialize)]
struct Event {
    id: u64,
    time: String,
    user: String,
    session: String,
    action: Action,
}

/// In the form that serde calls externally tagged, its default.
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
enum Action {
    View { page: String, referrer: Option<String>, seconds: f64, offset: i64 },
    Login { method: String, remember: bool },
    Logout,
    Purchase { order_id: u64, amount: f64, skus: Vec<String> },
    Comment(String),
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

impl Typed for Vec<u64> {
    fn digest(&self, sum: &mut Digest) {
        sum.shape += 11;
        self.iter().for_each(|value| sum.number(*value as f64));
    }
}

impl Typed for Vec<f64> {
    fn digest(&self, sum: &mut Digest) {
        sum.shape += 11;
        self.iter().for_each(|value| sum.number(*value));
    }
}

impl Typed for Vec<String> {
    fn digest(&self, sum: &mut Digest) {
        sum.shape += 11;
        self.iter().for_each(|value| sum.string(value));
    }
}

impl Typed for BTreeMap<String, u64> {
    fn digest(&self, sum: &mut Digest) {
        sum.shape += 13;
        for (name, value) in self {
            sum.names = sum.names.wrapping_add(hash(name));
            sum.number(*value as f64);
        }
    }
}

/// For these types the digest is that of the text, names included, without `null`: a value does not say whether a field was absent
/// or `null`.
macro_rules! typed_as_text {
    ($($name:ty),*) => {$(
        impl Typed for Vec<$name> {
            fn digest(&self, sum: &mut Digest) {
                sum.tree(&without_null(serde_json::to_value(self).expect("a value")));
            }
        }
    )*};
}
typed_as_text!(Order, Product, Event);

fn without_null(value: Value) -> Value {
    match value {
        Value::Array(elements) => elements.into_iter().map(without_null).collect(),
        Value::Object(members) => {
            members.into_iter().filter(|(_, member)| !member.is_null()).map(|(name, member)| (name, without_null(member))).collect()
        }
        other => other,
    }
}

type Failure = Box<dyn std::error::Error>;

/// One call on every document gives the size of the output.
type Call<'a> = Box<dyn FnMut() -> Result<usize, Failure> + 'a>;

struct Task<'a> {
    call: Call<'a>,
    digest: Option<Box<dyn Fn() -> Result<String, Failure> + 'a>>,
    output: Option<Box<dyn Fn(usize) -> Result<Vec<u8>, Failure> + 'a>>,
    /// One call whose result is kept.
    hold: Box<dyn Fn() -> Result<Box<dyn Kept + 'a>, Failure> + 'a>,
}

/// A result that is kept, whatever its type.
trait Kept {}
impl<T> Kept for T {}

/// A task that writes a text for each of `count` documents.
fn writing<'a>(count: usize, write: impl Fn(usize) -> Result<Vec<u8>, Failure> + Clone + 'a) -> Task<'a> {
    let output = write.clone();
    let hold = write.clone();
    Task {
        hold: Box::new(move || {
            let texts = (0..count).map(&hold).collect::<Result<Vec<_>, _>>()?;
            Ok(Box::new(texts) as Box<dyn Kept>)
        }),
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
fn reading<'a, T: 'a>(
    documents: &'a [&'a [u8]],
    read: impl Fn(&[u8]) -> Result<T, Failure> + Clone + 'a,
    digest: impl Fn(&T, &mut Digest) + 'a,
) -> Task<'a> {
    let again = read.clone();
    let hold = read.clone();
    Task {
        hold: Box::new(move || {
            let values = documents.iter().map(|document| hold(document)).collect::<Result<Vec<_>, _>>()?;
            Ok(Box::new(values) as Box<dyn Kept>)
        }),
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
            hold: Box::new(move || {
                let trees = documents.iter().map(|document| parse(document)).collect::<Result<Vec<_>, _>>()?;
                let mut sum = Use::default();
                trees.iter().for_each(|tree| sum.tree(tree));
                black_box(sum);
                Ok(Box::new(trees) as Box<dyn Kept>)
            }),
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
        ("read-typed" | "write-typed", "naturals") => typed_task::<Vec<u64>>(task, documents)?,
        ("read-typed" | "write-typed", "floats") => typed_task::<Vec<f64>>(task, documents)?,
        ("read-typed" | "write-typed", "strings") => typed_task::<Vec<String>>(task, documents)?,
        ("read-typed" | "write-typed", "map") => typed_task::<BTreeMap<String, u64>>(task, documents)?,
        ("read-typed" | "write-typed", "orders") => typed_task::<Vec<Order>>(task, documents)?,
        ("read-typed" | "write-typed", "products") => typed_task::<Vec<Product>>(task, documents)?,
        ("read-typed" | "write-typed", "events") => typed_task::<Vec<Event>>(task, documents)?,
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
    faults: f64,
    written: usize,
    before: u64,
    peak: u64,
    digest: String,
}

/// How often this process needed a new page of memory from the system: field 10 of /proc/self/stat.
fn page_faults() -> u64 {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
    let rest = stat.rsplit(')').next().unwrap_or_default(); // from field 3 on
    rest.split_whitespace().nth(7).and_then(|field| field.parse().ok()).unwrap_or(0)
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
    let faults = page_faults();
    for _ in 0..samples {
        report.times.push(time(&mut task.call, report.batch) / report.batch as f64);
    }
    if samples > 0 {
        report.faults = (page_faults() - faults) as f64 / (samples * report.batch) as f64;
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

/// What the C library, whose allocator Rust uses, says about its memory (`man mallinfo2`).
#[cfg(target_os = "linux")]
#[repr(C)]
struct Mallinfo {
    fields: [usize; 10],
}

#[repr(C)]
struct Timespec {
    seconds: i64,
    nanoseconds: i64,
}

// Of these only `clock_gettime` is on macOS; there the others are left out, with the functions that use them (`bench.py check` needs
// none of them).
unsafe extern "C" {
    #[cfg(target_os = "linux")]
    fn mallinfo2() -> Mallinfo;
    #[cfg(target_os = "linux")]
    fn malloc_trim(pad: usize) -> i32;
    fn clock_gettime(clock: i32, now: *mut Timespec) -> i32;
    #[cfg(target_os = "linux")]
    fn sched_getaffinity(thread: i32, size: usize, set: *mut [u64; 16]) -> i32;
    #[cfg(target_os = "linux")]
    fn sched_setaffinity(thread: i32, size: usize, set: *const [u64; 16]) -> i32;
}

/// Without `malloc_trim` and `mallinfo2` (macOS): nothing is known.
#[cfg(not(target_os = "linux"))]
fn settle() -> (usize, u64) {
    (0, 0)
}

/// Without `sched_setaffinity` (macOS) no thread can be pinned.
#[cfg(not(target_os = "linux"))]
fn pin(_i: usize) {
    panic!("cannot pin a thread on this system");
}

/// Give free memory back; the bytes in use, and the memory that the process has (in kB).
#[cfg(target_os = "linux")]
fn settle() -> (usize, u64) {
    // SAFETY: functions of the C library without conditions.
    let now = unsafe {
        malloc_trim(0);
        mallinfo2()
    };
    (now.fields[7] + now.fields[4], memory("VmRSS:"))
}

/// Keep this thread on the processor number `i` of those that the process may use, so that no two share one.
#[cfg(target_os = "linux")]
fn pin(i: usize) {
    let (mut all, mut one) = ([0u64; 16], [0u64; 16]);
    // SAFETY: both functions get a set of the size that is given; 0 is the calling thread.
    unsafe { sched_getaffinity(0, 128, &mut all) };
    let cpu = (0..1024).filter(|cpu| all[cpu / 64] >> (cpu % 64) & 1 == 1).nth(i).expect("a processor for each thread");
    one[cpu / 64] = 1 << (cpu % 64);
    assert_eq!(unsafe { sched_setaffinity(0, 128, &one) }, 0, "cannot pin a thread");
}

/// The processor time of all threads, in nanoseconds.
fn processor_time() -> f64 {
    let mut now = Timespec { seconds: 0, nanoseconds: 0 };
    // SAFETY: `now` is what the function expects; 2 is CLOCK_PROCESS_CPUTIME_ID.
    unsafe { clock_gettime(2, &mut now) };
    now.seconds as f64 * 1e9 + now.nanoseconds as f64
}

fn clean(note: &str) -> String {
    note.chars().take(150).map(|c| if c == '"' || c == '\\' || !(' '..='~').contains(&c) { ' ' } else { c }).collect()
}

/// The memory that one operation needs, and that its result keeps.
fn measure_memory(name: &str, documents: &[&[u8]], schema: &str, pointer: &str) -> String {
    let task = match make_task(name, documents, schema, pointer) {
        Ok(Some(task)) => task,
        Ok(None) => return format!("{{\"task\":\"{name}\",\"status\":\"unsupported\"}}"),
        Err(error) => {
            let note = clean(&error.to_string());
            return format!("{{\"task\":\"{name}\",\"status\":\"rejected\",\"note\":\"input: {note}\"}}");
        }
    };
    let (live_before, before) = settle();
    let _ = std::fs::write("/proc/self/clear_refs", "5");
    let result = black_box((task.hold)());
    let peak = memory("VmHWM:");
    let (live_after, after) = settle();
    let (status, note) = match &result {
        Ok(_) => ("ok", String::new()),
        Err(error) => ("rejected", clean(&error.to_string())),
    };
    black_box(&result);
    format!(
        "{{\"task\":\"{name}\",\"status\":\"{status}\",\"note\":\"{note}\",\"before_kb\":{before},\"peak_kb\":{peak},\"after_kb\":{after},\"live_before\":{live_before},\"live_after\":{live_after},\"documents\":{}}}",
        documents.len()
    )
}

/// `count` threads do a task again and again: each on texts and trees of its own, or all on the same. With `lines`,
/// the documents are shared out among them. Wall time and processor time from the moment when all are ready.
fn together(task: &str, documents: &[&[u8]], common: &[Value], lines: bool, shared: bool, count: usize, threads: usize, calls: u64) -> Result<(f64, f64), Failure> {
    let ready = Barrier::new(threads + 1);
    let go = Barrier::new(threads + 1);
    let (working, end) = (AtomicUsize::new(threads), Mutex::new(None));
    let (ready, go, working, end, n) = (&ready, &go, &working, &end, documents.len());
    std::thread::scope(|scope| {
        let running: Vec<_> = (0..threads)
            .map(|i| {
                scope.spawn(move || -> Result<(), String> {
                    pin(i);
                    let part = if lines { n * i / count..n * (i + 1) / count } else { 0..n };
                    let own: Vec<Vec<u8>> = if shared { vec![] } else { documents[part].iter().map(|text| text.to_vec()).collect() };
                    let texts: Vec<&[u8]> = if shared { documents.to_vec() } else { own.iter().map(|text| &text[..]).collect() };
                    let trees = matches!(task, "use" | "write");
                    let mine = if trees && !shared { texts.iter().map(|text| parse(text)).collect::<Result<Vec<_>, _>>() } else { Ok(vec![]) };
                    let used = if shared { common } else { mine.as_deref().unwrap_or_default() };
                    let work = || -> Result<(), String> {
                        match task {
                            "read" => for text in &texts { black_box(parse(text).map_err(|error| error.to_string())?); },
                            "read-use" => { black_box(use_all(&texts).map_err(|error| error.to_string())?); }
                            "use" => {
                                let mut sum = Use::default();
                                used.iter().for_each(|tree| sum.tree(black_box(tree)));
                                black_box(sum);
                            }
                            _ => for tree in used { black_box(serde_json::to_vec(tree).map_err(|error| error.to_string())?); },
                        }
                        Ok(())
                    };
                    let first = (0..calls).try_for_each(|_| work()); // the first calls are slow, and are not timed
                    ready.wait();
                    go.wait();
                    let rest = first.and_then(|()| (0..calls).try_for_each(|_| work()));
                    // The last one stops the clock. Only then may a thread free its texts and trees: that is not part of the task.
                    if working.fetch_sub(1, SeqCst) == 1 {
                        *end.lock().unwrap() = Some((processor_time(), Instant::now()));
                        working.store(usize::MAX, SeqCst);
                    }
                    while working.load(SeqCst) != usize::MAX {
                        std::thread::sleep(std::time::Duration::from_millis(1));
                    }
                    mine.as_ref().map_err(|error| error.to_string())?;
                    rest
                })
            })
            .collect();
        ready.wait();
        // Before they go: this thread may have to wait for a processor afterwards.
        let (cpu, start) = (processor_time(), Instant::now());
        go.wait();
        for thread in running {
            thread.join().map_err(|_| "a thread failed")??;
        }
        let (cpu_end, end) = end.lock().unwrap().ok_or("no thread finished")?;
        Ok(((end - start).as_nanos() as f64, cpu_end - cpu))
    })
}

/// Every thread makes at least so many calls, whatever the number of threads.
const LEAST_CALLS: u64 = 5;

fn measure_threads(task: &str, documents: &[&[u8]], lines: bool, shared: bool, count: usize, least: f64) -> Result<String, Failure> {
    if !matches!(task, "read" | "read-use" | "use" | "write") {
        return Ok(format!("{{\"task\":\"{task}\",\"status\":\"unsupported\"}}"));
    }
    let common = if shared && matches!(task, "use" | "write") { documents.iter().map(|text| parse(text)).collect::<Result<Vec<_>, _>>()? } else { vec![] };
    let mut calls = 1;
    for _ in 0..8 {
        let (wall, _) = together(task, documents, &common, lines, shared, count, 1, calls)?;
        if wall >= 0.8 * least {
            break;
        }
        calls = (calls * 100).min((calls as f64 * least / wall) as u64 + 1);
    }
    let calls = calls.max(LEAST_CALLS);
    let (wall, cpu) = together(task, documents, &common, lines, shared, count, count, calls)?;
    Ok(format!("{{\"task\":\"{task}\",\"status\":\"ok\",\"note\":\"\",\"calls\":{calls},\"wall_ns\":{wall:.0},\"cpu_ns\":{cpu:.0}}}"))
}

fn split<'a>(content: &'a [u8], lines: &str) -> Vec<&'a [u8]> {
    if lines == "lines" { content.split(|byte| *byte == b'\n').filter(|line| !line.is_empty()).collect() } else { vec![content] }
}

/// Whether the drivers know what they are asked for. A driver that does not must not answer.
fn known(task: &str, documents: &str, schema: &str) -> bool {
    let typed = matches!(task, "read-typed" | "write-typed");
    (typed || matches!(task, "validate" | "read" | "read-use" | "lookup" | "write" | "write-indented" | "update"))
        && matches!(documents, "one" | "lines")
        && (matches!(schema, "records" | "record" | "canada" | "naturals" | "floats" | "strings" | "map" | "orders" | "products" | "events") || (schema == "-" && !typed))
}

fn main() -> Result<(), Failure> {
    let arguments: Vec<String> = std::env::args().collect();
    let [_, _, name, file, lines, schema, pointer, samples, microseconds, digest, target] = &arguments[..] else {
        return Err("expected 10 arguments, see drivers/README.md".into());
    };
    if samples.starts_with("threads:") {
        let content = std::fs::read(file)?;
        let count = samples.split(':').nth(1).ok_or("threads:N:own")?.parse()?;
        println!("{}", measure_threads(name, &split(&content, lines), lines == "lines", samples.ends_with(":shared"), count, microseconds.parse::<f64>()? * 1000.0)?);
        return Ok(());
    }
    if samples == "memory" {
        if !known(name, lines, schema) {
            println!("{{\"task\":\"{name}\",\"status\":\"unsupported\"}}"); // an operation that only some libraries have
            return Ok(());
        }
        // The last argument names a small text of the same kind, so that the program itself is in memory.
        let (small, content) = (std::fs::read(target)?, std::fs::read(file)?);
        black_box(measure_memory(name, &split(&small, lines), schema, pointer));
        println!("{}", measure_memory(name, &split(&content, lines), schema, pointer));
        return Ok(());
    }
    if !known(name, lines, schema) {
        eprintln!("unknown: task {name}, documents {lines}, schema {schema}");
        std::process::exit(64);
    }
    let content = std::fs::read(file)?;
    let documents = split(&content, lines);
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
        "{{\"task\":\"{name}\",\"status\":\"{}\",\"note\":{},\"batch\":{},\"first_ns\":{:.0},\"samples_ns\":[{times}],\"faults\":{:.1},\"out_bytes\":{},\"rss_before_kb\":{},\"rss_peak_kb\":{},\"digest\":\"{}\"}}",
        report.status,
        serde_json::to_string(&report.note)?,
        report.batch,
        report.first,
        report.faults,
        report.written,
        report.before,
        report.peak,
        report.digest
    );
    Ok(())
}
