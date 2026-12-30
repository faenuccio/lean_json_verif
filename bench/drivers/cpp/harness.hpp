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
//   static constexpr bool simple_types           if read_typed has arrays of numbers and strings, and maps, too
//   static constexpr bool rich_types             if it has orders, products and events
//
// A task whose member is missing is reported as unsupported.
#pragma once

#ifdef __linux__  // macOS has neither: see `settle` and `pin`
#include <malloc.h>
#include <sched.h>
#endif
#include <sys/resource.h>
#include <time.h>

#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iterator>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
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
inline void digest_typed(const Canada& canada, Digest& digest) {
  for (auto& feature : canada.features)
    for (auto& ring : feature.geometry.coordinates)
      for (auto& point : ring)
        for (double coordinate : point) digest.number(coordinate);
}

inline void digest_typed(uint64_t value, Digest& digest) { digest.number(double(value)); }
inline void digest_typed(int64_t value, Digest& digest) { digest.number(double(value)); }
inline void digest_typed(double value, Digest& digest) { digest.number(value); }
inline void digest_typed(bool value, Digest& digest) { digest.boolean(value); }
inline void digest_typed(const std::string& value, Digest& digest) { digest.string(value); }
template <class T> void digest_typed(const std::vector<T>& values, Digest& digest) {
  digest.array();
  for (auto& value : values) digest_typed(value, digest);
}

// For the types with optional fields and alternatives the digest is that of the text, names included, without `null`: a value
// does not say whether a field was absent or `null`.
struct Fields {
  Digest& digest;
  explicit Fields(Digest& digest) : digest(digest) { digest.object(); }
  template <class T> Fields& operator()(std::string_view name, const T& value) {
    digest.name(name);
    digest_typed(value, digest);
    return *this;
  }
  template <class T> Fields& operator()(std::string_view name, const std::optional<T>& value) {
    return value ? (*this)(name, *value) : *this;
  }
};
inline void digest_typed(const Address& a, Digest& digest) {
  Fields{digest}("street", a.street)("city", a.city)("postcode", a.postcode)("region", a.region)("country", a.country);
}
inline void digest_typed(const Customer& c, Digest& digest) {
  Fields{digest}("id", c.id)("name", c.name)("email", c.email)("phone", c.phone)("address", c.address);
}
inline void digest_typed(const Item& i, Digest& digest) {
  Fields{digest}("sku", i.sku)("title", i.title)("quantity", i.quantity)("unitPrice", i.unitPrice)("discount", i.discount)("note", i.note);
}
inline void digest_typed(const Order& o, Digest& digest) {
  Fields{digest}("id", o.id)("createdAt", o.createdAt)("status", o.status)("customer", o.customer)("shippingAddress", o.shippingAddress)(
      "items", o.items)("total", o.total)("coupon", o.coupon)("gift", o.gift);
}
inline void digest_typed(const Product& p, Digest& digest) {
  Fields{digest}("id", p.id)("sku", p.sku)("title", p.title)("subtitle", p.subtitle)("description", p.description)("brand", p.brand)(
      "category", p.category)("barcode", p.barcode)("color", p.color)("price", p.price)("cost", p.cost)("taxRate", p.taxRate)(
      "weight", p.weight)("width", p.width)("height", p.height)("rating", p.rating)("reviewCount", p.reviewCount)("stock", p.stock)(
      "reserved", p.reserved)("supplierId", p.supplierId)("active", p.active)("featured", p.featured)("tags", p.tags)(
      "createdAt", p.createdAt)("updatedAt", p.updatedAt);
}
inline void digest_typed(const View& v, Digest& digest) {
  Fields{digest}("page", v.page)("referrer", v.referrer)("seconds", v.seconds)("offset", v.offset);
}
inline void digest_typed(const Login& l, Digest& digest) { Fields{digest}("method", l.method)("remember", l.remember); }
inline void digest_typed(const Purchase& p, Digest& digest) {
  Fields{digest}("orderId", p.orderId)("amount", p.amount)("skus", p.skus);
}
inline void digest_typed(const Action& action, Digest& digest) {
  if (auto view = std::get_if<View>(&action)) Fields{digest}("view", *view);
  else if (auto login = std::get_if<Login>(&action)) Fields{digest}("login", *login);
  else if (auto purchase = std::get_if<Purchase>(&action)) Fields{digest}("purchase", *purchase);
  else if (auto comment = std::get_if<Comment>(&action)) Fields{digest}("comment", comment->text);
  else digest.string("logout");
}
inline void digest_typed(const Event& e, Digest& digest) {
  Fields{digest}("id", e.id)("time", e.time)("user", e.user)("session", e.session)("action", e.action);
}

inline void digest_typed(const std::map<std::string, uint64_t>& values, Digest& digest) {
  digest.object();
  for (auto& [name, value] : values) { digest.name(name); digest.number(double(value)); }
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
  std::function<std::shared_ptr<void>()> hold = {};  // one call whose result is kept
};

// A result that is kept, whatever its type.
template <class T> std::shared_ptr<void> kept(std::vector<T>&& values) {
  values.shrink_to_fit();  // the list of the results is not theirs
  return std::make_shared<std::vector<T>>(std::move(values));
}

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
            {}, {}, [&] {
              std::vector<T> values;
              for (auto document : documents) values.push_back(driver.template read_typed<T>(document));
              return kept(std::move(values));
            }};
  }
  if constexpr (requires(T value) { driver.write_typed(value); }) {
  auto values = std::make_shared<std::vector<T>>();
  for (auto document : documents) values->push_back(driver.template read_typed<T>(document));
  return {[&driver, values] {
            size_t size = 0;
            for (auto& value : *values) { auto text = driver.write_typed(value); keep(text); size += text.size(); }
            return size;
          },
          {},
          [&driver, values](size_t i) { auto text = driver.write_typed((*values)[i]); return std::string(text.data(), text.size()); },
          {},
          [&driver, values] {
            std::vector<decltype(driver.write_typed((*values)[0]))> texts;
            for (auto& value : *values) texts.push_back(driver.write_typed(value));
            return kept(std::move(texts));
          }};
  }
  return {};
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
            {}, {}, [&] {
              std::vector<typename Driver::Tree> trees;
              for (auto document : documents) trees.push_back(driver.read(document));
              return kept(std::move(trees));
            }};
  }
  if (task == "read-use") {
    auto use = [&] {
      Use sum;
      for (auto document : documents) { auto tree = driver.read(document); driver.visit(tree, sum); }
      return sum;
    };
    return {[use] { Use sum = use(); keep(sum); return size_t(0); }, {}, {}, [use] { return use().text(); }, [&] {
              Use sum;
              std::vector<typename Driver::Tree> trees;
              for (auto document : documents) { trees.push_back(driver.read(document)); driver.visit(trees.back(), sum); }
              keep(sum);
              return kept(std::move(trees));
            }};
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
              [&driver, trees, indented](size_t i) { auto text = driver.write((*trees)[i], indented); return std::string(text.data(), text.size()); },
              {},
              [&driver, trees, indented] {
                std::vector<decltype(driver.write((*trees)[0], indented))> texts;
                for (auto& tree : *trees) texts.push_back(driver.write(tree, indented));
                return kept(std::move(texts));
              }};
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
      if constexpr (requires { Driver::simple_types; }) {
        if (schema == "naturals") return typed_task<Driver, std::vector<uint64_t>>(driver, task, documents);
        if (schema == "floats") return typed_task<Driver, std::vector<double>>(driver, task, documents);
        if (schema == "strings") return typed_task<Driver, std::vector<std::string>>(driver, task, documents);
        if (schema == "map") return typed_task<Driver, std::map<std::string, uint64_t>>(driver, task, documents);
      }
      if constexpr (requires { Driver::rich_types; }) {
        if (schema == "orders") return typed_task<Driver, std::vector<Order>>(driver, task, documents);
        if (schema == "products") return typed_task<Driver, std::vector<Product>>(driver, task, documents);
        if (schema == "events") return typed_task<Driver, std::vector<Event>>(driver, task, documents);
      }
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
         among(documents, {"one", "lines"}) && (among(schema, {"records", "record", "canada", "naturals", "floats", "strings", "map", "orders", "products", "events"}) || (schema == "-" && !typed));
}

// Every document in memory of its own, followed by `padding` readable bytes.
struct Copies {
  std::vector<std::string> texts;
  std::vector<std::string_view> views;
  Copies(const std::vector<std::string_view>& documents, size_t begin, size_t end, size_t padding) {
    for (size_t i = begin; i < end; i++) {
      auto& text = texts.emplace_back();
      text.reserve(documents[i].size() + padding);
      text = documents[i];
    }
    views.assign(texts.begin(), texts.end());
  }
};

// The memory that one operation needs, and that its result keeps. The first time, on a small text, is only for having the
// program itself in memory.
template <class Driver>
void measure_memory(const std::string& library, const std::string& task, const std::vector<std::string_view>& documents, const std::string& schema,
                    const std::string& pointer, bool last) {
  Driver driver(library);
  if constexpr (requires { driver.keep_trees(); }) driver.keep_trees();
  std::string status = "ok", note;
  // Give free memory back; the bytes in use, and the memory that the process has.
#ifdef __linux__
  auto settle = [] {
    malloc_trim(0);
    struct mallinfo2 now = mallinfo2();
    return std::pair<size_t, long>(now.uordblks + now.hblkhd, memory("VmRSS:"));
  };
#else
  auto settle = [] { return std::pair<size_t, long>(0, 0); };  // nothing is known without `mallinfo2` and /proc
#endif
  std::pair<size_t, long> before, after;
  long peak = 0;
  try {
    Task prepared = make_task(driver, task, documents, schema, pointer);
    if (!prepared.hold) {
      status = "unsupported";
    } else {
      before = settle();
      std::ofstream("/proc/self/clear_refs") << "5";
      std::shared_ptr<void> result;
      try { result = prepared.hold(); } catch (const std::exception& error) { status = "rejected"; note = error.what(); }
      peak = memory("VmHWM:");
      after = settle();
      keep(result);
    }
  } catch (const std::exception& error) { status = "rejected"; note = std::string("input: ") + error.what(); }
  for (char& c : note) if (c == '"' || c == '\\' || (unsigned char)c < 32 || (unsigned char)c > 126) c = ' ';
  if (last)
    std::printf("{\"task\":\"%s\",\"status\":\"%s\",\"note\":\"%s\",\"before_kb\":%ld,\"peak_kb\":%ld,\"after_kb\":%ld,\"live_before\":%zu,\"live_after\":%zu,\"documents\":%zu}\n",
                task.c_str(), status.c_str(), note.c_str(), before.second, peak, after.second, before.first, after.first, documents.size());
}

// How often this process needed a new page of memory from the system.
inline long page_faults() {
  rusage usage;
  getrusage(RUSAGE_SELF, &usage);
  return usage.ru_minflt;
}

// Keep this thread on the processor number `i` of those that the process may use, so that no two share one.
inline void pin(size_t i) {
#ifndef __linux__
  (void)i;
  throw std::runtime_error("cannot pin a thread on this system");
#else
  cpu_set_t all, one;
  sched_getaffinity(0, sizeof all, &all);
  CPU_ZERO(&one);
  for (int cpu = 0; cpu < CPU_SETSIZE; cpu++)
    if (CPU_ISSET(cpu, &all) && i-- == 0) CPU_SET(cpu, &one);
  if (sched_setaffinity(0, sizeof one, &one) != 0) throw std::runtime_error("cannot pin a thread");
#endif
}

// Every thread makes at least so many calls, whatever the number of threads.
constexpr size_t least_calls = 5;

// `count` threads do a task again and again: each on texts and trees of its own, or all on the same. With `lines`, the
// documents are shared out among them.
template <class Driver>
void measure_threads(const std::string& library, const std::string& task, const std::vector<std::string_view>& documents, bool lines,
                     bool shared, size_t count, double least, size_t padding) {
  using Tree = typename Driver::Tree;
  bool trees = task == "use" || task == "write", known = trees || task == "read" || task == "read-use";
  if constexpr (!requires(Driver driver, Tree& tree) { driver.write(tree, false); }) known = known && task != "write";
  if (!known) { std::printf("{\"task\":\"%s\",\"status\":\"unsupported\"}\n", task.c_str()); return; }
  auto read_all = [](Driver& driver, const std::vector<std::string_view>& texts) {
    if constexpr (requires { driver.keep_trees(); }) driver.keep_trees();
    std::vector<Tree> result;
    for (auto text : texts) result.push_back(driver.read(text));
    return result;
  };
  Driver common_driver(library);
  std::vector<Tree> common;
  if (shared && trees) common = read_all(common_driver, documents);
  // Wall time and processor time from the moment when all are ready.
  auto processor = [] { timespec now; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &now); return now.tv_sec * 1e9 + now.tv_nsec; };
  auto together = [&](size_t threads, size_t calls) {
    std::atomic<size_t> ready = 0, done = 0;
    double cpu_end = 0;
    std::chrono::steady_clock::time_point stopped;
    std::atomic<bool> go = false;
    std::atomic<bool> failed = false;
    std::vector<std::thread> running;
    for (size_t i = 0; i < threads; i++) running.emplace_back([&, i] {
      try {
        pin(i);
        Driver driver(library);
        size_t begin = lines ? documents.size() * i / count : 0, end = lines ? documents.size() * (i + 1) / count : documents.size();
        std::optional<Copies> own;
        std::vector<Tree> mine;
        std::vector<std::string_view> texts;
        if (!shared) {
          own.emplace(documents, begin, end, padding);
          texts = own->views;
          if (trees) mine = read_all(driver, texts);
        } else {
          texts = documents;
        }
        std::vector<Tree>& used = shared ? common : mine;
        auto work = [&] {
          Use sum;
          size_t size = 0;
          if (trees) {
            for (auto& tree : used) {
              if (task == "use") driver.visit(tree, sum);
              else if constexpr (requires { driver.write(tree, false); }) { auto text = driver.write(tree, false); size += text.size(); }
            }
          } else {
            for (auto text : texts) { auto tree = driver.read(text); keep(tree); if (task == "read-use") driver.visit(tree, sum); }
          }
          keep(sum);
          keep(size);
        };
        for (size_t call = 0; call < calls; call++) work();  // the first calls are slow, and are not timed
        ready++;
        while (!go && !failed) std::this_thread::sleep_for(std::chrono::milliseconds(1));
        for (size_t call = 0; call < calls; call++) work();
        // The last one stops the clock. Only then may a thread free its texts and trees: that is not part of the task.
        if (done.fetch_add(1) + 1 == threads) { stopped = std::chrono::steady_clock::now(); cpu_end = processor(); go = false; }
        while (go && !failed) std::this_thread::sleep_for(std::chrono::milliseconds(1));
      } catch (const std::exception&) { failed = true; ready++; }
    });
    while (ready < threads) std::this_thread::sleep_for(std::chrono::milliseconds(1));
    double cpu = processor();
    auto start = std::chrono::steady_clock::now();
    go = true;
    for (auto& thread : running) thread.join();
    if (failed) throw std::runtime_error("rejected");
    return std::pair(std::chrono::duration<double, std::nano>(stopped - start).count(), cpu_end - cpu);
  };
  try {
    size_t calls = 1;
    for (int i = 0; i < 8; i++) {
      double wall = together(1, calls).first;
      if (wall >= 0.8 * least) break;
      calls = std::min(calls * 100, size_t(calls * least / wall) + 1);
    }
    calls = std::max(calls, least_calls);
    auto [wall, cpu] = together(count, calls);
    std::printf("{\"task\":\"%s\",\"status\":\"ok\",\"note\":\"\",\"calls\":%zu,\"wall_ns\":%.0f,\"cpu_ns\":%.0f}\n", task.c_str(), calls, wall, cpu);
  } catch (const std::exception& error) {
    std::printf("{\"task\":\"%s\",\"status\":\"rejected\",\"note\":\"%s\"}\n", task.c_str(), error.what());
  }
}

// The documents in a file: all of it, or its lines.
inline std::vector<std::string_view> load(const std::string& file, bool lines, size_t padding, std::string& content) {
  std::ifstream input(file, std::ios::binary | std::ios::ate);
  if (!input) { std::fprintf(stderr, "cannot read %s\n", file.c_str()); std::exit(2); }
  const size_t size = input.tellg();
  content.reserve(size + padding);
  content.resize(size);
  input.seekg(0);
  input.read(content.data(), size);
  std::vector<std::string_view> documents;
  if (!lines) return {content};
  std::string_view rest(content);
  while (!rest.empty()) {
    size_t end = rest.find('\n');
    if (end != rest.npos) content[rest.data() - content.data() + end] = '\0';
    documents.push_back(rest.substr(0, end));
    rest.remove_prefix(end == rest.npos ? rest.size() : end + 1);
  }
  return documents;
}

template <class Driver> int run(int argc, char** argv, size_t padding = 0) {
  if (argc != 11) { std::fprintf(stderr, "expected 10 arguments, see drivers/README.md\n"); return 2; }
  const std::string library = argv[1], name = argv[2], file = argv[3], schema = argv[5], pointer = argv[6], target = argv[10];
  const std::string mode = argv[7];
  const bool lines = argv[4] == std::string("lines"), want_digest = argv[9] == std::string("1");
  if (mode.starts_with("threads:")) {
    std::string content;
    auto documents = load(file, lines, padding, content);
    measure_threads<Driver>(library, name, documents, lines, mode.ends_with(":shared"), std::atol(mode.c_str() + 8), std::atof(argv[8]) * 1000, padding);
    return 0;
  }
  if (mode == "memory" && !known(name, argv[4], schema)) {  // an operation that only some libraries have
    std::printf("{\"task\":\"%s\",\"status\":\"unsupported\"}\n", name.c_str());
    return 0;
  }
  if (!known(name, argv[4], schema)) {
    std::fprintf(stderr, "unknown: task %s, documents %s, schema %s\n", argv[2], argv[4], argv[5]);
    return 64;
  }
  if (mode == "memory") {
    // The last argument names a small text of the same kind.
    std::string small_content, content;
    auto small = load(target, lines, padding, small_content), documents = load(file, lines, padding, content);
    measure_memory<Driver>(library, name, small, schema, pointer, false);
    measure_memory<Driver>(library, name, documents, schema, pointer, true);
    return 0;
  }
  long samples = std::atol(argv[7]);
  // `xN`: every sample is a batch of N calls.
  const size_t fixed = argv[8][0] == 'x' ? std::strtoull(argv[8] + 1, nullptr, 10) : 0;
  const double least = fixed ? 0 : std::atof(argv[8]) * 1000;

  std::string content;
  auto documents = load(file, lines, padding, content);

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
  double first = 0, faults = 0;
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
      const long faults_before = page_faults();
      for (long i = 0; i < samples; i++) times.push_back(time(task, batch) / batch);
      if (samples > 0) faults = double(page_faults() - faults_before) / double(batch * samples);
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
  std::printf("],\"faults\":%.1f,\"out_bytes\":%zu,\"rss_before_kb\":%ld,\"rss_peak_kb\":%ld,\"digest\":\"%s\"}\n", faults, written, before, peak, digest.c_str());
  return 0;
}
