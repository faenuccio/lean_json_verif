// Node's `JSON.parse` and `JSON.stringify`, which are those of V8, written in C++. The text is read from bytes, as
// `JSON.parse(buffer.toString())` does, and written to bytes in UTF-8: both conversions are timed, see "The same input" in
// ../../README.md. JavaScript has no types to read into; like the driver of Python, this one reads `records` and `record`
// only, into a class whose fields are checked by hand. See ../README.md for the protocol.
//
// Node compiles the code of this driver while it runs (the parser and the writer themselves are compiled before), so each
// process warms up before the samples are taken: see `warmUp`. The start of the process is not timed.

import { readFileSync, writeFileSync } from "node:fs";

const PRIME = 4294967291;
const MASK = (1n << 64n) - 1n;

// What a timed call made, so that it cannot be left out.
let sink;

class Record {
  constructor(id, name, email, active, score, tags) {
    this.id = id;
    this.name = name;
    this.email = email;
    this.active = active;
    this.score = score;
    this.tags = tags;
  }
}

/** A record from an object of a tree; refuses a field of a wrong type, and a required field that is missing. */
function toRecord(value) {
  if (typeof value !== "object" || value === null || Array.isArray(value)) throw new TypeError("a record is an object");
  const { id, name, email = null, active, score, tags } = value;
  if (!Number.isSafeInteger(id) || id < 0) throw new TypeError("id");
  if (typeof name !== "string") throw new TypeError("name");
  if (email !== null && typeof email !== "string") throw new TypeError("email");
  if (typeof active !== "boolean") throw new TypeError("active");
  if (typeof score !== "number") throw new TypeError("score");
  if (!Array.isArray(tags)) throw new TypeError("tags");
  for (const tag of tags) if (typeof tag !== "string") throw new TypeError("tags");
  return new Record(id, name, email, active, score, tags);
}

// The digest, see ../README.md. It is not timed, so it may count bytes in UTF-8, and compute in BigInt.
class Digest {
  shape = 0n;
  names = 0n;
  strings = 0n;
  numbers = 0n;

  static hash(text) {
    const bytes = Buffer.from(text, "utf8");
    let h = 0;
    for (const byte of bytes) h = (h * 256 + byte) % PRIME;
    return BigInt(h + bytes.length);
  }
  add(weight) {
    this.shape = (this.shape + BigInt(weight)) & MASK;
  }
  number(value) {
    this.add(5);
    const view = new DataView(new ArrayBuffer(8));
    view.setFloat64(0, value);
    const bits = view.getBigUint64(0) % BigInt(PRIME);
    this.numbers = (this.numbers + bits * bits) & MASK;
  }
  string(text) {
    this.add(7);
    this.strings = (this.strings + Digest.hash(text)) & MASK;
  }
  name(text) {
    this.names = (this.names + Digest.hash(text)) & MASK;
  }
  tree(value) {
    if (value === null) this.add(1);
    else if (value === false) this.add(2);
    else if (value === true) this.add(3);
    else if (typeof value === "number") this.number(value);
    else if (typeof value === "string") this.string(value);
    else if (Array.isArray(value)) {
      this.add(11);
      for (const element of value) this.tree(element);
    } else {
      this.add(13);
      for (const [name, member] of Object.entries(value)) {
        this.name(name);
        this.tree(member);
      }
    }
  }
  record(record) {
    this.add(13);
    this.number(record.id);
    this.string(record.name);
    if (record.email === null) this.add(1);
    else this.string(record.email);
    this.add(record.active ? 3 : 2);
    this.number(record.score);
    this.add(11);
    for (const tag of record.tags) this.string(tag);
  }
  text() {
    return [this.shape, this.names, this.strings, this.numbers].map((sum) => sum.toString(16)).join(":");
  }
}

/** What `read-use` does with every value: as little as possible, but enough that it must be there. A string is counted
 * in the units of JavaScript, those of UTF-16. */
function use(tree) {
  let values = 0;
  let names = 0;
  let strings = 0;
  let numbers = 0;
  const waiting = [tree];
  while (waiting.length > 0) {
    const value = waiting.pop();
    values++;
    if (typeof value === "string") {
      if (value.length > 0) strings += value.length + value.charCodeAt(value.length - 1);
    } else if (typeof value === "number") {
      numbers += value;
    } else if (value === true) {
      numbers += 1;
    } else if (Array.isArray(value)) {
      for (const element of value) waiting.push(element);
    } else if (value !== null && typeof value === "object") {
      for (const name in value) {
        if (name.length > 0) names += name.length + name.charCodeAt(name.length - 1);
        waiting.push(value[name]);
      }
    }
  }
  return values + names + strings + numbers;
}

/** The sums that the compiled drivers report for `read-use`; they count bytes in UTF-8, which is not what is timed. */
function useDigest(trees) {
  let values = 0n;
  let names = 0n;
  let strings = 0n;
  const touch = (text) => {
    const bytes = Buffer.from(text, "utf8");
    return bytes.length > 0 ? BigInt(bytes.length + bytes[bytes.length - 1]) : 0n;
  };
  const waiting = trees.slice();
  while (waiting.length > 0) {
    const value = waiting.pop();
    values++;
    if (typeof value === "string") strings += touch(value);
    else if (Array.isArray(value)) {
      for (const element of value) waiting.push(element); // a spread of many arguments fails
    }
    else if (value !== null && typeof value === "object") {
      for (const [name, member] of Object.entries(value)) {
        names += touch(name);
        waiting.push(member);
      }
    }
  }
  return `${values.toString(16)}:${names.toString(16)}:${strings.toString(16)}:0`;
}

const parse = (bytes) => JSON.parse(bytes.toString("utf8"));
const write = (value, indented) => Buffer.from(indented ? JSON.stringify(value, null, 2) : JSON.stringify(value), "utf8");

/** The container and the key of the place that a JSON Pointer names, which must be there: `update` replaces a value, and
 * adds none. */
function find(tree, pointer) {
  const path = pointer.split("/").slice(1);
  const last = path.pop();
  for (const key of path) {
    tree = Object.hasOwn(tree, key) ? tree[Array.isArray(tree) ? Number(key) : key] : undefined;
    if (typeof tree !== "object" || tree === null) throw new Error("no such place");
  }
  const key = Array.isArray(tree) ? Number(last) : last;
  if (!Object.hasOwn(tree, key)) throw new Error("no such place");
  return [tree, key];
}

/** A task that makes a value from each document. */
function reading(documents, read, digest) {
  return {
    call() {
      for (const document of documents) sink = read(document);
      return 0;
    },
    digest:
      digest &&
      (() => {
        const sum = new Digest();
        for (const document of documents) digest(sum, read(document));
        return sum.text();
      }),
    hold: () => documents.map(read),
  };
}

/** A task that writes a text for each of `count` documents. */
function writing(count, make) {
  return {
    call() {
      let size = 0;
      for (let i = 0; i < count; i++) {
        sink = make(i);
        size += sink.length;
      }
      return size;
    },
    output: make,
    hold: () => Array.from({ length: count }, (_, i) => make(i)),
  };
}

/** The task, or `null` if the library does not have it. Throws if a writing task cannot read its input. For `canada`,
 * `strings` and the like a JavaScript program would use the arrays and objects as they are, so there is no typed task; the
 * types `orders`, `products` and `events` are not written for JavaScript. */
function makeTask(task, documents, schema, pointer) {
  const count = documents.length;
  switch (task) {
    case "read":
      return reading(documents, parse, (sum, tree) => sum.tree(tree));
    case "read-use":
      return {
        call() {
          let total = 0;
          for (const document of documents) total += use(parse(document));
          sink = total;
          return 0;
        },
        digest: () => useDigest(documents.map(parse)),
        hold() {
          const trees = documents.map(parse);
          sink = trees.reduce((total, tree) => total + use(tree), 0);
          return trees;
        },
      };
    case "lookup":
      return reading(
        documents,
        (document) => {
          const [container, key] = find(parse(document), pointer);
          const found = container[key];
          if (typeof found !== "string") throw new Error("no string at this place");
          return found;
        },
        (sum, text) => sum.string(text),
      );
    case "update":
      return writing(count, (i) => {
        const tree = parse(documents[i]);
        const [container, key] = find(tree, pointer);
        container[key] = "changed";
        return write(tree, false);
      });
    case "write":
    case "write-indented": {
      const trees = documents.map(parse);
      const indented = task === "write-indented";
      return writing(count, (i) => write(trees[i], indented));
    }
    case "read-typed":
    case "write-typed": {
      if (schema !== "records" && schema !== "record") return null;
      const readTyped =
        schema === "records"
          ? (document) => {
              const tree = parse(document);
              if (!Array.isArray(tree)) throw new TypeError("records are an array");
              return tree.map(toRecord);
            }
          : (document) => toRecord(parse(document));
      if (task === "read-typed") {
        const digest =
          schema === "records"
            ? (sum, records) => {
                sum.add(11);
                for (const record of records) sum.record(record);
              }
            : (sum, record) => sum.record(record);
        return reading(documents, readTyped, digest);
      }
      const values = documents.map(readTyped);
      return writing(count, (i) => write(values[i], false));
    }
    default:
      return null; // `validate`: there is no function that checks a text without building its value
  }
}

/** A field of /proc/self/status, in kB. */
function memory(field) {
  const line = readFileSync("/proc/self/status", "utf8")
    .split("\n")
    .find((line) => line.startsWith(field));
  return line ? Number.parseInt(line.slice(field.length), 10) : 0;
}

function clearRefs() {
  try {
    writeFileSync("/proc/self/clear_refs", "5"); // start the peak afresh
  } catch {}
}

const elapsed = (start) => Number(process.hrtime.bigint() - start);

/** The duration of `calls` calls, in nanoseconds. A rejection is timed like a success. */
function time(task, calls) {
  const start = process.hrtime.bigint();
  for (let i = 0; i < calls; i++) {
    try {
      sink = task.call();
    } catch {}
  }
  return elapsed(start);
}

/** Calls before the samples, until the time of a call stops falling: at least 1 second, at most 5, in windows of at
 * least 100 ms; the compiler of V8 works meanwhile. The time of a call at the end. Not when a call takes more than 2
 * seconds; nor with a fixed batch, whose number of calls must not depend on the time (see `counters.py`); nor when the
 * suite sets BENCH_WARM_UP=0, as it does for the adversarial inputs, whose processes have a short limit of time. */
const WARM_LEAST = 1e9;
const WARM_MOST = 5e9;
const WINDOW = 1e8;

function warmUp(task, first) {
  let spent = 0;
  let each = Math.max(first, 1);
  let best = Number.POSITIVE_INFINITY;
  while (spent < WARM_MOST) {
    const calls = Math.max(1, Math.floor(WINDOW / each));
    const total = time(task, calls);
    spent += total;
    each = Math.max(total / calls, 1);
    if (spent >= WARM_LEAST && each > best * 0.98) break;
    best = Math.min(best, each);
  }
  return each;
}

function measure(name, task, samples, least, fixed, wantDigest, target, count) {
  const report = { task: name, status: "ok", note: "", batch: fixed || 1 };
  clearRefs();
  const before = memory("VmRSS:");
  const start = process.hrtime.bigint();
  let written = 0;
  try {
    written = task.call();
  } catch (error) {
    report.status = "rejected";
    report.note = String(error).slice(0, 150);
  }
  const first = elapsed(start);
  const peak = memory("VmHWM:");
  if (!fixed) samples = first > 10e9 ? 0 : first > 2e9 ? Math.min(samples, 3) : samples;
  // After a warm-up, the batch is set from the time of a warm call, not from the cold first one.
  const warm = samples > 0 && !fixed && first <= 2e9 && process.env.BENCH_WARM_UP !== "0";
  const estimate = warm ? warmUp(task, first) : first;
  if (samples > 0 && least > 0 && estimate < least) {
    // The first call is slow, so the size of a batch is set from later ones.
    let each = estimate;
    for (let i = 0; i < 6; i++) {
      report.batch = Math.floor(least / Math.max(each, 1)) + 1;
      const total = time(task, report.batch);
      each = total / report.batch;
      if (total >= least * 0.8) break;
    }
  }
  const faultsBefore = process.resourceUsage().minorPageFault;
  const times = [];
  for (let i = 0; i < samples; i++) times.push(Math.round((time(task, report.batch) / report.batch) * 10) / 10);
  const faults = samples > 0 ? (process.resourceUsage().minorPageFault - faultsBefore) / (samples * report.batch) : 0;
  let digest = "";
  if (report.status === "ok" && wantDigest && task.digest) digest = task.digest();
  if (report.status === "ok" && target !== "-" && task.output) {
    const texts = [];
    for (let i = 0; i < count; i++) texts.push(task.output(i), Buffer.from("\n"));
    writeFileSync(target, Buffer.concat(texts));
  }
  return {
    ...report,
    first_ns: first,
    samples_ns: times,
    faults: Math.round(faults * 10) / 10,
    out_bytes: written,
    rss_before_kb: before,
    rss_peak_kb: peak,
    digest,
  };
}

/** Give free memory back; the bytes in use, as V8 counts them (with the memory of buffers outside its heap), and the
 * memory that the process has. `gc` is there because the suite starts Node with `--expose-gc`. */
function settle() {
  globalThis.gc();
  globalThis.gc();
  const usage = process.memoryUsage();
  return [usage.heapUsed + usage.external, memory("VmRSS:")];
}

/** The memory that one operation needs, and that its result keeps. */
function measureMemory(name, documents, schema, pointer) {
  let task;
  try {
    task = makeTask(name, documents, schema, pointer);
  } catch (error) {
    return { task: name, status: "rejected", note: `input: ${error}`.slice(0, 150) };
  }
  if (!task) return { task: name, status: "unsupported" };
  const [liveBefore, before] = settle();
  clearRefs();
  let status = "ok";
  let note = "";
  let result;
  try {
    result = task.hold();
  } catch (error) {
    status = "rejected";
    note = String(error).slice(0, 150);
  }
  const peak = memory("VmHWM:");
  const [liveAfter, after] = settle();
  sink = result;
  return {
    task: name,
    status,
    note,
    before_kb: before,
    peak_kb: peak,
    after_kb: after,
    live_before: liveBefore,
    live_after: liveAfter,
    documents: documents.length,
  };
}

/** The documents in a file: all of it, or its lines that are not empty. */
function split(content, lines) {
  if (lines !== "lines") return [content];
  const documents = [];
  let start = 0;
  while (start < content.length) {
    let end = content.indexOf(10, start);
    if (end < 0) end = content.length;
    if (end > start) documents.push(content.subarray(start, end));
    start = end + 1;
  }
  return documents;
}

/** Whether the drivers know what they are asked for. A driver that does not must not answer. */
function known(task, documents, schema) {
  const typed = task === "read-typed" || task === "write-typed";
  const tasks = ["validate", "read", "read-use", "lookup", "write", "write-indented", "update"];
  const schemas = ["records", "record", "canada", "naturals", "floats", "strings", "map", "orders", "products", "events"];
  return (typed || tasks.includes(task)) && ["one", "lines"].includes(documents) && (schemas.includes(schema) || (schema === "-" && !typed));
}

function main() {
  const [name, file, lines, schema, pointer, samples, microseconds, digest, target] = process.argv.slice(3);
  if (process.argv.length !== 12) {
    console.error("expected 10 arguments, see drivers/README.md");
    process.exit(2);
  }
  if (samples.startsWith("threads:")) {
    console.log(JSON.stringify({ task: name, status: "unsupported" })); // several threads are not measured for Node
    return;
  }
  if (samples === "memory") {
    if (!known(name, lines, schema)) {
      console.log(JSON.stringify({ task: name, status: "unsupported" }));
      return;
    }
    // The last argument names a small text of the same kind, so that the program itself is in memory.
    sink = measureMemory(name, split(readFileSync(target), lines), schema, pointer);
    console.log(JSON.stringify(measureMemory(name, split(readFileSync(file), lines), schema, pointer)));
    return;
  }
  if (!known(name, lines, schema)) {
    console.error(`unknown: task ${name}, documents ${lines}, schema ${schema}`);
    process.exit(64);
  }
  const documents = split(readFileSync(file), lines);
  let task;
  try {
    task = makeTask(name, documents, schema, pointer);
  } catch (error) {
    // A writing task whose input the library does not read.
    console.log(JSON.stringify({ task: name, status: "rejected", note: `input: ${error}`.slice(0, 150) }));
    return;
  }
  if (!task) {
    console.log(JSON.stringify({ task: name, status: "unsupported" }));
    return;
  }
  // `xN`: every sample is a batch of N calls.
  const fixed = microseconds.startsWith("x") ? Number.parseInt(microseconds.slice(1), 10) : 0;
  const least = fixed ? 0 : Number(microseconds) * 1000;
  console.log(JSON.stringify(measure(name, task, Number.parseInt(samples, 10), least, fixed, digest === "1", target, documents.length)));
}

main();
