// What the C and C++ drivers share: arguments, timing, digest. See ../README.md for the protocol.
//
// A driver defines a class with some of these members, and calls `run<Driver>`:
//
//   Tree read(std::string_view)                  throws if the text is rejected
//   void keep_trees()                            called before reading trees that are to be kept
//   void visit(Tree&, Visitor&)                  a template: tell the visitor (Digest or Use) every value
//   bool validate(std::string_view)
//   Text write(Tree&, bool indented)             Text has data() and size()
//   std::string lookup(std::string_view, const std::string& pointer)
//   Text update(std::string_view, const std::string& pointer, std::string_view value)
//   T read_typed<T>(std::string_view)            T is one of the types in schema.hpp
//   Text write_typed(const T&)
//
// A task whose member is missing is reported as unsupported.
#pragma once

#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iterator>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

#include "schema.hpp"

inline std::string hexadecimal(uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
  char buffer[80];
  std::snprintf(buffer, sizeof buffer, "%llx:%llx:%llx:%llx", (unsigned long long)a, (unsigned long long)b,
                (unsigned long long)c, (unsigned long long)d);
  return buffer;
}

struct Digest {
  static constexpr uint64_t prime = 4294967291;
  uint64_t shape = 0, names = 0, strings = 0, numbers = 0;

  static uint64_t hash(std::string_view text) {
    uint64_t h = 0;
    for (unsigned char byte : text) h = (h * 256 + byte) % prime;
    return h + text.size();
  }
  void null() { shape += 1; }
  void boolean(bool value) { shape += value ? 3 : 2; }
  void number(double value) {
    shape += 5;
    uint64_t bits = std::bit_cast<uint64_t>(value) % prime;
    numbers += bits * bits;
  }
  void string(std::string_view text) { shape += 7; strings += hash(text); }
  void array() { shape += 11; }
  void object() { shape += 13; }
  void name(std::string_view text) { names += hash(text); }
  std::string text() const { return hexadecimal(shape, names, strings, numbers); }
};

// What `read-use` does with every value: as little as possible, but enough that it must be there.
struct Use {
  uint64_t values = 0, names = 0, strings = 0, numbers = 0;

  static uint64_t touch(std::string_view text) { return text.empty() ? 0 : text.size() + (unsigned char)text.back(); }
  void null() { values++; }
  void boolean(bool value) { values++; numbers += value; }
  void number(double value) { values++; numbers += std::bit_cast<uint64_t>(value); }
  void string(std::string_view text) { values++; strings += touch(text); }
  void array() { values++; }
  void object() { values++; }
  void name(std::string_view text) { names += touch(text); }
  // The sum of the numbers is left out: its meaning depends on the type of number of the library.
  std::string text() const { return hexadecimal(values, names, strings, 0); }
};

inline void digest_typed(const Record& record, Digest& digest) {
  digest.object();
  digest.number(double(record.id));
  digest.string(record.name);
  if (record.email) digest.string(*record.email); else digest.null();
  digest.boolean(record.active);
  digest.number(record.score);
  digest.array();
  for (auto& tag : record.tags) digest.string(tag);
}
inline void digest_typed(const std::vector<Record>& records, Digest& digest) {
  digest.array();
  for (auto& record : records) digest_typed(record, digest);
}
inline void digest_typed(const Canada& canada, Digest& digest) {
  for (auto& feature : canada.features)
    for (auto& ring : feature.geometry.coordinates)
      for (auto& point : ring)
        for (double coordinate : point) digest.number(coordinate);
}

// Make the compiler believe that `value` is used.
template <class T> inline void keep(T& value) { asm volatile("" : : "g"(&value) : "memory"); }

// A field of /proc/self/status, in kB.
inline long memory(const std::string& field) {
  std::ifstream status("/proc/self/status");
  for (std::string line; std::getline(status, line);)
    if (line.starts_with(field)) return std::atol(line.c_str() + field.size() + 1);
  return 0;
}

struct Task {
  std::function<size_t()> call;                // one call on every document; the size of the output
  std::function<void(Digest&)> digest;         // the digest of the result, if it is a value
  std::function<std::string(size_t)> output;   // the text written for one document, if it is a text
  std::function<std::string()> sums = {};      // the sums of `read-use`, which stand for its digest
};

template <class Driver, class T>
Task typed_task(Driver& driver, const std::string& task, const std::vector<std::string_view>& documents) {
  if (task == "read-typed") {
    return {[&] {
              for (auto document : documents) { T value = driver.template read_typed<T>(document); keep(value); }
              return size_t(0);
            },
            [&](Digest& digest) {
              for (auto document : documents) digest_typed(driver.template read_typed<T>(document), digest);
            },
            {}};
  }
  auto values = std::make_shared<std::vector<T>>();
  for (auto document : documents) values->push_back(driver.template read_typed<T>(document));
  return {[&driver, values] {
            size_t size = 0;
            for (auto& value : *values) { auto text = driver.write_typed(value); keep(text); size += text.size(); }
            return size;
          },
          {},
          [&driver, values](size_t i) { auto text = driver.write_typed((*values)[i]); return std::string(text.data(), text.size()); }};
}

// The task, or an empty one if the library does not have it.
template <class Driver>
Task make_task(Driver& driver, const std::string& task, const std::vector<std::string_view>& documents,
               const std::string& schema, const std::string& pointer) {
  if (task == "read") {
    return {[&] {
              for (auto document : documents) { auto tree = driver.read(document); keep(tree); }
              return size_t(0);
            },
            [&](Digest& digest) {
              for (auto document : documents) { auto tree = driver.read(document); driver.visit(tree, digest); }
            },
            {}};
  }
  if (task == "read-use") {
    auto use = [&] {
      Use sum;
      for (auto document : documents) { auto tree = driver.read(document); driver.visit(tree, sum); }
      return sum;
    };
    return {[use] { Use sum = use(); keep(sum); return size_t(0); }, {}, {}, [use] { return use().text(); }};
  }
  if (task == "validate") {
    if constexpr (requires { driver.validate(std::string_view()); })
      return {[&] {
                for (auto document : documents)
                  if (!driver.validate(document)) throw std::runtime_error("not valid");
                return size_t(0);
              }, {}, {}};
  }
  if (task == "write" || task == "write-indented") {
    if constexpr (requires { driver.write(std::declval<typename Driver::Tree&>(), true); }) {
      auto trees = std::make_shared<std::vector<typename Driver::Tree>>();
      trees->reserve(documents.size());
      if constexpr (requires { driver.keep_trees(); }) driver.keep_trees();
      for (auto document : documents) trees->push_back(driver.read(document));
      bool indented = task == "write-indented";
      return {[&driver, trees, indented] {
                size_t size = 0;
                for (auto& tree : *trees) { auto text = driver.write(tree, indented); keep(text); size += text.size(); }
                return size;
              },
              {},
              [&driver, trees, indented](size_t i) { auto text = driver.write((*trees)[i], indented); return std::string(text.data(), text.size()); }};
    }
  }
  if (task == "lookup") {
    if constexpr (requires { driver.lookup(std::string_view(), pointer); })
      return {[&] {
                size_t size = 0;
                for (auto document : documents) { auto text = driver.lookup(document, pointer); keep(text); size += text.size(); }
                return size;
              },
              [&](Digest& digest) {
                for (auto document : documents) digest.string(driver.lookup(document, pointer));
              },
              {}};
  }
  if (task == "update") {
    if constexpr (requires { driver.update(std::string_view(), pointer, std::string_view()); })
      return {[&] {
                size_t size = 0;
                for (auto document : documents) { auto text = driver.update(document, pointer, "changed"); keep(text); size += text.size(); }
                return size;
              },
              {},
              [&](size_t i) { auto text = driver.update(documents[i], pointer, "changed"); return std::string(text.data(), text.size()); }};
  }
  if constexpr (requires { driver.write_typed(Record()); }) {
    if (task == "read-typed" || task == "write-typed") {
      if (schema == "records") return typed_task<Driver, std::vector<Record>>(driver, task, documents);
      if (schema == "record") return typed_task<Driver, Record>(driver, task, documents);
      if (schema == "canada") return typed_task<Driver, Canada>(driver, task, documents);
    }
  }
  return {};
}

// Every document is followed by a zero byte, as some libraries want. `padding` is the number of readable bytes that the library wants after the text.
// Whether the drivers know what they are asked for. A driver that does not must not answer.
inline bool known(const std::string& task, const std::string& documents, const std::string& schema) {
  auto among = [](const std::string& word, std::initializer_list<const char*> words) {
    return std::find(words.begin(), words.end(), word) != words.end();
  };
  bool typed = among(task, {"read-typed", "write-typed"});
  return (typed || among(task, {"validate", "read", "read-use", "lookup", "write", "write-indented", "update"})) &&
         among(documents, {"one", "lines"}) && (among(schema, {"records", "record", "canada"}) || (schema == "-" && !typed));
}

template <class Driver> int run(int argc, char** argv, size_t padding = 0) {
  if (argc != 11) { std::fprintf(stderr, "expected 10 arguments, see drivers/README.md\n"); return 2; }
  const std::string library = argv[1], name = argv[2], file = argv[3], schema = argv[5], pointer = argv[6], target = argv[10];
  if (!known(name, argv[4], schema)) {
    std::fprintf(stderr, "unknown: task %s, documents %s, schema %s\n", argv[2], argv[4], argv[5]);
    return 64;
  }
  const bool lines = argv[4] == std::string("lines"), want_digest = argv[9] == std::string("1");
  long samples = std::atol(argv[7]);
  // `xN`: every sample is a batch of N calls.
  const size_t fixed = argv[8][0] == 'x' ? std::strtoull(argv[8] + 1, nullptr, 10) : 0;
  const double least = fixed ? 0 : std::atof(argv[8]) * 1000;

  std::ifstream input(file, std::ios::binary | std::ios::ate);
  if (!input) { std::fprintf(stderr, "cannot read %s\n", file.c_str()); return 2; }
  const size_t size = input.tellg();
  std::string content;
  content.reserve(size + padding);
  content.resize(size);
  input.seekg(0);
  input.read(content.data(), size);
  std::vector<std::string_view> documents;
  if (lines) {
    std::string_view rest(content);
    while (!rest.empty()) {
      size_t end = rest.find('\n');
      if (end != rest.npos) content[rest.data() - content.data() + end] = '\0';
      documents.push_back(rest.substr(0, end));
      rest.remove_prefix(end + 1);
    }
  } else {
    documents.push_back(content);
  }

  auto time = [](const Task& task, size_t calls) {
    auto start = std::chrono::steady_clock::now();
    for (size_t i = 0; i < calls; i++) { size_t size = task.call(); keep(size); }
    return std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - start).count();
  };

  Driver driver(library);
  Task task;
  std::string status = "ok", note, digest;
  std::vector<double> times;
  size_t batch = 1, written = 0;
  double first = 0;
  long before = 0, peak = 0;
  bool prepared = false;
  try {
    task = make_task(driver, name, documents, schema, pointer);
    prepared = true;
    if (!task.call) {
      status = "unsupported";
    } else {
      std::ofstream("/proc/self/clear_refs") << "5";  // start the peak afresh
      before = memory("VmRSS:");
      auto start = std::chrono::steady_clock::now();
      auto elapsed = [&] { return std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - start).count(); };
      try {
        written = task.call();
        first = elapsed();
      } catch (const std::exception& error) {
        first = elapsed();
        status = "rejected";
        note = error.what();
        // Time the rejection like a success.
        task.call = [call = task.call] { try { return call(); } catch (const std::exception&) { return size_t(0); } };
      }
      peak = memory("VmHWM:");
      if (fixed) batch = fixed;
      else if (first > 10e9) samples = 0; else if (first > 2e9) samples = std::min(samples, 3l);
      if (samples > 0 && least > 0 && first < least) {
        // The first call is slow, so the size of a batch is set from later ones.
        double each = first;
        for (int i = 0; i < 6; i++) {
          batch = size_t(least / std::max(each, 1.0)) + 1;
          double total = time(task, batch);
          each = total / batch;
          if (total >= least * 0.8) break;
        }
      }
      for (long i = 0; i < samples; i++) times.push_back(time(task, batch) / batch);
      if (status == "ok" && want_digest && task.digest) { Digest sum; task.digest(sum); digest = sum.text(); }
      if (status == "ok" && want_digest && task.sums) digest = task.sums();
      if (status == "ok" && target != "-" && task.output) {
        std::ofstream output(target, std::ios::binary);
        for (size_t i = 0; i < documents.size(); i++) output << task.output(i) << '\n';
      }
    }
  } catch (const std::exception& error) {
    if (prepared) { std::fprintf(stderr, "%s\n", error.what()); return 1; }
    status = "rejected";  // a writing task whose input the library does not read
    note = std::string("input: ") + error.what();
  }
  for (char& c : note) if (c == '"' || c == '\\' || (unsigned char)c < 32 || (unsigned char)c > 126) c = ' ';
  if (note.size() > 150) note.resize(150);
  std::printf("{\"task\":\"%s\",\"status\":\"%s\",\"note\":\"%s\",\"batch\":%zu,\"first_ns\":%.0f,\"samples_ns\":[", name.c_str(), status.c_str(), note.c_str(), batch, first);
  for (size_t i = 0; i < times.size(); i++) std::printf("%s%.1f", i ? "," : "", times[i]);
  std::printf("],\"out_bytes\":%zu,\"rss_before_kb\":%ld,\"rss_peak_kb\":%ld,\"digest\":\"%s\"}\n", written, before, peak, digest.c_str());
  return 0;
}
