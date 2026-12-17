// simdjson: its tree ("DOM") interface for the generic tasks, its On-Demand interface for typed
// reading and for looking up one member, and its string builder for typed writing. The tree cannot be
// changed, so there is no `update`. As recommended, one parser is kept for all calls: its memory is
// allocated by the first.
#include <simdjson.h>

#include "harness.hpp"

using namespace simdjson;

// The text is followed by enough readable bytes: the harness reserves them.
static padded_string_view padded(std::string_view text) {
  return padded_string_view(text.data(), text.size(), text.size() + SIMDJSON_PADDING);
}

static void fill(ondemand::value item, Record& record) {
  ondemand::object object = item.get_object();
  record.id = object["id"].get_uint64();
  record.name = std::string_view(object["name"]);
  ondemand::value email = object["email"];
  if (!email.is_null()) record.email = std::string_view(email);
  record.active = object["active"].get_bool();
  record.score = object["score"].get_double();
  for (auto tag : object["tags"].get_array()) record.tags.emplace_back(std::string_view(tag));
}
static void fill(ondemand::document& document, Record& record) { fill(ondemand::value(document.get_value()), record); }
static void fill(ondemand::document& document, std::vector<Record>& records) {
  for (auto item : document.get_array()) fill(item.value(), records.emplace_back());
}
static void fill(ondemand::document& document, std::vector<uint64_t>& values) {
  for (auto item : document.get_array()) values.push_back(item.get_uint64());
}
static void fill(ondemand::document& document, std::vector<double>& values) {
  for (auto item : document.get_array()) values.push_back(item.get_double());
}
static void fill(ondemand::document& document, std::vector<std::string>& values) {
  for (auto item : document.get_array()) values.emplace_back(std::string_view(item));
}
static void fill(ondemand::document& document, std::map<std::string, uint64_t>& values) {
  for (auto field : document.get_object()) {
    std::string name(std::string_view(field.unescaped_key()));
    values.insert_or_assign(std::move(name), uint64_t(field.value()));
  }
}
static void fill(ondemand::document& document, Canada& canada) {
  canada.type = std::string_view(document["type"]);
  for (auto item : document["features"].get_array()) {
    Feature& feature = canada.features.emplace_back();
    feature.type = std::string_view(item["type"]);
    feature.properties.name = std::string_view(item["properties"]["name"]);
    ondemand::object geometry = item["geometry"].get_object();
    feature.geometry.type = std::string_view(geometry["type"]);
    for (auto line : geometry["coordinates"].get_array()) {
      Ring& ring = feature.geometry.coordinates.emplace_back();
      for (auto pair : line.get_array()) {
        size_t i = 0;
        auto& point = ring.emplace_back();
        for (auto coordinate : pair.get_array()) {
          if (i == 2) throw std::runtime_error("two coordinates expected");
          point[i++] = coordinate.get_double();
        }
      }
    }
  }
}

using Builder = builder::string_builder;
template <class Items, class Put> static void list(Builder& out, const Items& items, Put put) {
  out.start_array();
  bool first = true;
  for (auto& item : items) {
    if (!first) out.append_comma();
    first = false;
    put(item);
  }
  out.end_array();
}
static void put(Builder& out, const Record& record) {
  out.start_object();
  out.append_key_value<"id">(record.id);
  out.append_comma();
  out.append_key_value<"name">(record.name);
  out.append_comma();
  if (record.email) out.append_key_value<"email">(*record.email); else out.append_raw("\"email\":null");
  out.append_comma();
  out.append_key_value<"active">(record.active);
  out.append_comma();
  out.append_key_value<"score">(record.score);
  out.append_raw(",\"tags\":");
  list(out, record.tags, [&](const std::string& tag) { out.escape_and_append_with_quotes(tag); });
  out.end_object();
}
static void put(Builder& out, const std::vector<Record>& records) {
  list(out, records, [&](const Record& record) { put(out, record); });
}
static void put(Builder& out, const Canada& canada) {
  out.start_object();
  out.append_key_value<"type">(canada.type);
  out.append_raw(",\"features\":");
  list(out, canada.features, [&](const Feature& feature) {
    out.start_object();
    out.append_key_value<"type">(feature.type);
    out.append_raw(",\"properties\":{");
    out.append_key_value<"name">(feature.properties.name);
    out.append_raw("},\"geometry\":{");
    out.append_key_value<"type">(feature.geometry.type);
    out.append_raw(",\"coordinates\":");
    list(out, feature.geometry.coordinates, [&](const Ring& ring) {
      list(out, ring, [&](const std::array<double, 2>& point) {
        list(out, point, [&](double coordinate) { out.append(coordinate); });
      });
    });
    out.append_raw("}}");
  });
  out.end_object();
}

struct Driver {
  // A tree lives in its parser, so each tree that is kept needs a parser of its own.
  struct Tree {
    std::unique_ptr<dom::parser> owner;
    dom::element root;
  };
  bool bigint;
  static constexpr bool simple_types = true;
  bool keeping = false;
  dom::parser parser;
  ondemand::parser on_demand;

  explicit Driver(const std::string& library) : bigint(library == "simdjson-bigint") { parser.number_as_string(bigint); }

  void keep_trees() { keeping = true; }
  Tree read(std::string_view text) {
    if (!keeping) return {nullptr, parser.parse(padded(text))};
    auto own = std::make_unique<dom::parser>();
    own->number_as_string(bigint);
    dom::element root = own->parse(padded(text));
    return {std::move(own), root};
  }
  std::string write(const Tree& tree, bool indented) { return indented ? prettify(tree.root) : minify(tree.root); }
  std::string lookup(std::string_view text, const std::string& pointer) {
    ondemand::document document = on_demand.iterate(padded(text));
    return std::string(std::string_view(document.at_pointer(pointer)));
  }
  template <class T> T read_typed(std::string_view text) {
    ondemand::document document = on_demand.iterate(padded(text));
    T value;
    fill(document, value);
    return value;
  }
  template <class T> requires requires(Builder out, const T& value) { put(out, value); } std::string write_typed(const T& value) {
    Builder out;
    put(out, value);
    std::string text;
    if (auto error = out.move_to(text)) throw simdjson_error(error);
    return text;
  }

  template <class Visitor> void visit(const Tree& tree, Visitor& sum) { visit(tree.root, sum); }
  template <class Visitor> void visit(dom::element value, Visitor& sum) {
    switch (value.type()) {
      case dom::element_type::NULL_VALUE: sum.null(); break;
      case dom::element_type::BOOL: sum.boolean(value.get_bool()); break;
      case dom::element_type::STRING: sum.string(value.get_string()); break;
      case dom::element_type::BIGINT: sum.number(std::strtod(std::string(std::string_view(value.get_bigint())).c_str(), nullptr)); break;
      case dom::element_type::ARRAY:
        sum.array();
        for (auto element : value.get_array()) visit(element, sum);
        break;
      case dom::element_type::OBJECT:
        sum.object();
        for (auto [name, member] : value.get_object()) { sum.name(name); visit(member, sum); }
        break;
      default: sum.number(value.get_double());
    }
  }
};

int main(int argc, char** argv) { return run<Driver>(argc, argv, SIMDJSON_PADDING); }
