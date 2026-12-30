// RapidJSON, in its default mode and in a strict one (correct rounding, UTF-8 validated).
//
// Its text may be given as zero-terminated or with a length. The source recommends the former ("should
// be faster"), and only for it are strings scanned 16 bytes at a time, so that is the default here; it is slower
// for some inputs, so the other is measured too, as `rapidjson-length`.
#include <rapidjson/document.h>
#include <rapidjson/error/en.h>
#include <rapidjson/pointer.h>
#include <rapidjson/prettywriter.h>
#include <rapidjson/reader.h>
#include <rapidjson/stringbuffer.h>
#include <rapidjson/writer.h>

#include "harness.hpp"

using rapidjson::Document;
using rapidjson::StringBuffer;
using rapidjson::Value;

struct Text {
  StringBuffer buffer;
  const char* data() const { return buffer.GetString(); }
  size_t size() const { return buffer.GetSize(); }
};

static std::string_view string(const Value& value) {
  if (!value.IsString()) throw std::runtime_error("a string expected");
  return {value.GetString(), value.GetStringLength()};
}

static void fill(const Value& value, Record& record) {
  record.id = value["id"].GetUint64();
  record.name = string(value["name"]);
  if (const Value& email = value["email"]; !email.IsNull()) record.email = string(email);
  record.active = value["active"].GetBool();
  record.score = value["score"].GetDouble();
  auto tags = value["tags"].GetArray();
  record.tags.reserve(tags.Size());
  for (auto& tag : tags) record.tags.emplace_back(string(tag));
}
static void fill(const Value& value, std::vector<Record>& records) {
  records.reserve(value.Size());
  for (auto& record : value.GetArray()) fill(record, records.emplace_back());
}
static void fill(const Value& value, Canada& canada) {
  canada.type = string(value["type"]);
  for (auto& item : value["features"].GetArray()) {
    Feature& feature = canada.features.emplace_back();
    feature.type = string(item["type"]);
    feature.properties.name = string(item["properties"]["name"]);
    feature.geometry.type = string(item["geometry"]["type"]);
    for (auto& line : item["geometry"]["coordinates"].GetArray()) {
      Ring& ring = feature.geometry.coordinates.emplace_back();
      ring.reserve(line.Size());
      for (auto& pair : line.GetArray()) ring.push_back({pair[0].GetDouble(), pair[1].GetDouble()});
    }
  }
}

using Writer = rapidjson::Writer<StringBuffer>;
static void put(Writer& writer, const std::string& text) { writer.String(text.data(), rapidjson::SizeType(text.size())); }
static void put(Writer& writer, const Record& record) {
  writer.StartObject();
  writer.Key("id"); writer.Uint64(record.id);
  writer.Key("name"); put(writer, record.name);
  writer.Key("email"); if (record.email) put(writer, *record.email); else writer.Null();
  writer.Key("active"); writer.Bool(record.active);
  writer.Key("score"); writer.Double(record.score);
  writer.Key("tags"); writer.StartArray();
  for (auto& tag : record.tags) put(writer, tag);
  writer.EndArray();
  writer.EndObject();
}
static void put(Writer& writer, const std::vector<Record>& records) {
  writer.StartArray();
  for (auto& record : records) put(writer, record);
  writer.EndArray();
}
static void put(Writer& writer, const Canada& canada) {
  writer.StartObject();
  writer.Key("type"); put(writer, canada.type);
  writer.Key("features"); writer.StartArray();
  for (auto& feature : canada.features) {
    writer.StartObject();
    writer.Key("type"); put(writer, feature.type);
    writer.Key("properties"); writer.StartObject();
    writer.Key("name"); put(writer, feature.properties.name);
    writer.EndObject();
    writer.Key("geometry"); writer.StartObject();
    writer.Key("type"); put(writer, feature.geometry.type);
    writer.Key("coordinates"); writer.StartArray();
    for (auto& ring : feature.geometry.coordinates) {
      writer.StartArray();
      for (auto& point : ring) {
        writer.StartArray();
        writer.Double(point[0]);
        writer.Double(point[1]);
        writer.EndArray();
      }
      writer.EndArray();
    }
    writer.EndArray();
    writer.EndObject();
    writer.EndObject();
  }
  writer.EndArray();
  writer.EndObject();
}

template <unsigned flags, bool with_length = false> struct Driver {
  using Tree = std::unique_ptr<Document>;

  // A tree has a memory pool of its own, of at least 64 KB. Trees that are kept share one, since there
  // may be 100 000 of them.
  std::unique_ptr<rapidjson::MemoryPoolAllocator<>> shared;

  explicit Driver(const std::string&) {}
  void keep_trees() { shared = std::make_unique<rapidjson::MemoryPoolAllocator<>>(); }
  static void check(const rapidjson::ParseResult& result) {
    if (!result) throw std::runtime_error(rapidjson::GetParseError_En(result.Code()));
  }
  Tree read(std::string_view text) {
    auto tree = std::make_unique<Document>(shared.get());
    if constexpr (with_length) tree->template Parse<flags>(text.data(), text.size()); else tree->template Parse<flags>(text.data());
    check(*tree);
    return tree;
  }
  bool validate(std::string_view text) {
    rapidjson::BaseReaderHandler<> handler;
    if constexpr (with_length) {
      rapidjson::MemoryStream memory(text.data(), text.size());
      rapidjson::EncodedInputStream<rapidjson::UTF8<>, rapidjson::MemoryStream> stream(memory);
      return bool(rapidjson::Reader().Parse<flags>(stream, handler));
    } else {
      rapidjson::StringStream stream(text.data());
      return bool(rapidjson::Reader().Parse<flags>(stream, handler));
    }
  }
  Text write(const Tree& tree, bool indented) {
    Text text;
    if (indented) {
      rapidjson::PrettyWriter<StringBuffer> writer(text.buffer);
      tree->Accept(writer);
    } else {
      Writer writer(text.buffer);
      tree->Accept(writer);
    }
    return text;
  }
  std::string lookup(std::string_view text, const std::string& pointer) {
    Tree tree = read(text);
    const Value* value = rapidjson::Pointer(pointer.data(), pointer.size()).Get(*tree);
    if (!value) throw std::runtime_error("no such place");
    return std::string(string(*value));
  }
  Text update(std::string_view text, const std::string& pointer, std::string_view value) {
    Tree tree = read(text);
    Value* target = rapidjson::Pointer(pointer.data(), pointer.size()).Get(*tree);
    if (!target) throw std::runtime_error("no such place");
    target->SetString(value.data(), rapidjson::SizeType(value.size()), tree->GetAllocator());
    return write(tree, false);
  }
  template <class T> T read_typed(std::string_view text) {
    Tree tree = read(text);
    T value;
    fill(*tree, value);
    return value;
  }
  template <class T> Text write_typed(const T& value) {
    Text text;
    Writer writer(text.buffer);
    put(writer, value);
    return text;
  }

  template <class Visitor> void visit(const Tree& tree, Visitor& sum) { visit(static_cast<const Value&>(*tree), sum); }
  template <class Visitor> void visit(const Value& value, Visitor& sum) {
    switch (value.GetType()) {
      case rapidjson::kNullType: sum.null(); break;
      case rapidjson::kFalseType: sum.boolean(false); break;
      case rapidjson::kTrueType: sum.boolean(true); break;
      case rapidjson::kStringType: sum.string(string(value)); break;
      case rapidjson::kNumberType: sum.number(value.GetDouble()); break;
      case rapidjson::kArrayType:
        sum.array();
        for (auto& element : value.GetArray()) visit(element, sum);
        break;
      case rapidjson::kObjectType:
        sum.object();
        for (auto& member : value.GetObject()) { sum.name(string(member.name)); visit(member.value, sum); }
        break;
    }
  }
};

int main(int argc, char** argv) {
  using namespace rapidjson;
  if (argc > 1 && argv[1] == std::string("rapidjson-strict"))
    return run<Driver<kParseFullPrecisionFlag | kParseValidateEncodingFlag>>(argc, argv);
  if (argc > 1 && argv[1] == std::string("rapidjson-length")) return run<Driver<kParseDefaultFlags, true>>(argc, argv);
  return run<Driver<kParseDefaultFlags>>(argc, argv);
}
