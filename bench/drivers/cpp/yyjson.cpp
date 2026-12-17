// yyjson. It has no separate validation, and no typed interface: typed values are filled from its
// tree and written through a mutable tree, as its documentation shows.
#include <yyjson.h>

#include "harness.hpp"

struct FreeDocument {
  void operator()(yyjson_doc* document) const { yyjson_doc_free(document); }
  void operator()(yyjson_mut_doc* document) const { yyjson_mut_doc_free(document); }
};
using Document = std::unique_ptr<yyjson_doc, FreeDocument>;
using MutableDocument = std::unique_ptr<yyjson_mut_doc, FreeDocument>;

// A text allocated by yyjson.
struct Text {
  std::unique_ptr<char, decltype(&std::free)> content;
  size_t length;
  Text(char* text, size_t size) : content(text, &std::free), length(size) {
    if (!text) throw std::runtime_error("yyjson cannot write this value");
  }
  const char* data() const { return content.get(); }
  size_t size() const { return length; }
};

static std::string_view string(yyjson_val* value) {
  if (!yyjson_is_str(value)) throw std::runtime_error("a string expected");
  return {yyjson_get_str(value), yyjson_get_len(value)};
}
static double number(yyjson_val* value) {
  return yyjson_is_raw(value) ? std::strtod(yyjson_get_raw(value), nullptr) : yyjson_get_num(value);
}

static void fill(yyjson_val* value, Record& record) {
  record.id = yyjson_get_uint(yyjson_obj_get(value, "id"));
  record.name = string(yyjson_obj_get(value, "name"));
  yyjson_val* email = yyjson_obj_get(value, "email");
  if (!yyjson_is_null(email)) record.email = string(email);
  record.active = yyjson_get_bool(yyjson_obj_get(value, "active"));
  record.score = yyjson_get_num(yyjson_obj_get(value, "score"));
  size_t i, count;
  yyjson_val *tag, *tags = yyjson_obj_get(value, "tags");
  record.tags.reserve(yyjson_arr_size(tags));
  yyjson_arr_foreach(tags, i, count, tag) record.tags.emplace_back(string(tag));
}
static void fill(yyjson_val* value, std::vector<Record>& records) {
  size_t i, count;
  yyjson_val* record;
  records.reserve(yyjson_arr_size(value));
  yyjson_arr_foreach(value, i, count, record) fill(record, records.emplace_back());
}
static void fill(yyjson_val* value, std::vector<uint64_t>& values) {
  size_t i, count;
  yyjson_val* item;
  values.reserve(yyjson_arr_size(value));
  yyjson_arr_foreach(value, i, count, item) values.push_back(yyjson_get_uint(item));
}
static void fill(yyjson_val* value, std::vector<double>& values) {
  size_t i, count;
  yyjson_val* item;
  values.reserve(yyjson_arr_size(value));
  yyjson_arr_foreach(value, i, count, item) values.push_back(yyjson_get_num(item));
}
static void fill(yyjson_val* value, std::vector<std::string>& values) {
  size_t i, count;
  yyjson_val* item;
  values.reserve(yyjson_arr_size(value));
  yyjson_arr_foreach(value, i, count, item) values.emplace_back(string(item));
}
static void fill(yyjson_val* value, std::map<std::string, uint64_t>& values) {
  size_t i, count;
  yyjson_val *name, *item;
  yyjson_obj_foreach(value, i, count, name, item) values.insert_or_assign(std::string(string(name)), yyjson_get_uint(item));
}
static void fill(yyjson_val* value, Canada& canada) {
  canada.type = string(yyjson_obj_get(value, "type"));
  size_t i, j, k, features, rings, points;
  yyjson_val *item, *line, *pair;
  yyjson_arr_foreach(yyjson_obj_get(value, "features"), i, features, item) {
    Feature& feature = canada.features.emplace_back();
    feature.type = string(yyjson_obj_get(item, "type"));
    feature.properties.name = string(yyjson_obj_get(yyjson_obj_get(item, "properties"), "name"));
    yyjson_val* geometry = yyjson_obj_get(item, "geometry");
    feature.geometry.type = string(yyjson_obj_get(geometry, "type"));
    yyjson_arr_foreach(yyjson_obj_get(geometry, "coordinates"), j, rings, line) {
      Ring& ring = feature.geometry.coordinates.emplace_back();
      ring.reserve(yyjson_arr_size(line));
      yyjson_arr_foreach(line, k, points, pair)
        ring.push_back({yyjson_get_num(yyjson_arr_get_first(pair)), yyjson_get_num(yyjson_arr_get_last(pair))});
    }
  }
}

static yyjson_mut_val* string(yyjson_mut_doc* doc, const std::string& text) {
  return yyjson_mut_strn(doc, text.data(), text.size());
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Record& record) {
  yyjson_mut_val* object = yyjson_mut_obj(doc);
  yyjson_mut_obj_add_uint(doc, object, "id", record.id);
  yyjson_mut_obj_add_val(doc, object, "name", string(doc, record.name));
  yyjson_mut_obj_add_val(doc, object, "email", record.email ? string(doc, *record.email) : yyjson_mut_null(doc));
  yyjson_mut_obj_add_bool(doc, object, "active", record.active);
  yyjson_mut_obj_add_real(doc, object, "score", record.score);
  yyjson_mut_val* tags = yyjson_mut_obj_add_arr(doc, object, "tags");
  for (auto& tag : record.tags) yyjson_mut_arr_append(tags, string(doc, tag));
  return object;
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const std::vector<Record>& records) {
  yyjson_mut_val* array = yyjson_mut_arr(doc);
  for (auto& record : records) yyjson_mut_arr_append(array, build(doc, record));
  return array;
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Canada& canada) {
  yyjson_mut_val* object = yyjson_mut_obj(doc);
  yyjson_mut_obj_add_val(doc, object, "type", string(doc, canada.type));
  yyjson_mut_val* features = yyjson_mut_obj_add_arr(doc, object, "features");
  for (auto& feature : canada.features) {
    yyjson_mut_val* item = yyjson_mut_arr_add_obj(doc, features);
    yyjson_mut_obj_add_val(doc, item, "type", string(doc, feature.type));
    yyjson_mut_val* properties = yyjson_mut_obj_add_obj(doc, item, "properties");
    yyjson_mut_obj_add_val(doc, properties, "name", string(doc, feature.properties.name));
    yyjson_mut_val* geometry = yyjson_mut_obj_add_obj(doc, item, "geometry");
    yyjson_mut_obj_add_val(doc, geometry, "type", string(doc, feature.geometry.type));
    yyjson_mut_val* rings = yyjson_mut_obj_add_arr(doc, geometry, "coordinates");
    for (auto& ring : feature.geometry.coordinates) {
      yyjson_mut_val* line = yyjson_mut_arr_add_arr(doc, rings);
      for (auto& point : ring) {
        yyjson_mut_val* pair = yyjson_mut_arr_add_arr(doc, line);
        yyjson_mut_arr_add_real(doc, pair, point[0]);
        yyjson_mut_arr_add_real(doc, pair, point[1]);
      }
    }
  }
  return object;
}

struct Driver {
  using Tree = Document;
  yyjson_read_flag flags;
  static constexpr bool simple_types = true;

  explicit Driver(const std::string& library)
      : flags(library == "yyjson-raw" ? YYJSON_READ_NUMBER_AS_RAW : YYJSON_READ_NOFLAG) {}

  Tree read(std::string_view text) {
    yyjson_read_err error;
    Tree tree(yyjson_read_opts(const_cast<char*>(text.data()), text.size(), flags, nullptr, &error));
    if (!tree) throw std::runtime_error(error.msg);
    return tree;
  }
  Text write(const Tree& tree, bool indented) {
    size_t size = 0;
    char* text = yyjson_write(tree.get(), indented ? YYJSON_WRITE_PRETTY : YYJSON_WRITE_NOFLAG, &size);
    return {text, size};
  }
  std::string lookup(std::string_view text, const std::string& pointer) {
    Tree tree = read(text);
    return std::string(string(yyjson_doc_ptr_getn(tree.get(), pointer.data(), pointer.size())));
  }
  Text update(std::string_view text, const std::string& pointer, std::string_view value) {
    Tree tree = read(text);
    MutableDocument copy(yyjson_doc_mut_copy(tree.get(), nullptr));
    yyjson_mut_val* target = yyjson_mut_doc_ptr_getn(copy.get(), pointer.data(), pointer.size());
    if (!target || !yyjson_mut_set_strn(target, value.data(), value.size())) throw std::runtime_error("no such place");
    size_t size = 0;
    char* result = yyjson_mut_write(copy.get(), YYJSON_WRITE_NOFLAG, &size);
    return {result, size};
  }
  template <class T> T read_typed(std::string_view text) {
    Tree tree = read(text);
    T value;
    fill(yyjson_doc_get_root(tree.get()), value);
    return value;
  }
  template <class T> requires requires(yyjson_mut_doc* doc, const T& value) { build(doc, value); } Text write_typed(const T& value) {
    MutableDocument doc(yyjson_mut_doc_new(nullptr));
    yyjson_mut_doc_set_root(doc.get(), build(doc.get(), value));
    size_t size = 0;
    char* text = yyjson_mut_write(doc.get(), YYJSON_WRITE_NOFLAG, &size);
    return {text, size};
  }

  template <class Visitor> void visit(const Tree& tree, Visitor& sum) { visit(yyjson_doc_get_root(tree.get()), sum); }
  template <class Visitor> void visit(yyjson_val* value, Visitor& sum) {
    size_t i, count;
    yyjson_val *name, *item;
    switch (yyjson_get_type(value)) {
      case YYJSON_TYPE_NULL: sum.null(); break;
      case YYJSON_TYPE_BOOL: sum.boolean(yyjson_get_bool(value)); break;
      case YYJSON_TYPE_STR: sum.string(string(value)); break;
      case YYJSON_TYPE_ARR:
        sum.array();
        yyjson_arr_foreach(value, i, count, item) visit(item, sum);
        break;
      case YYJSON_TYPE_OBJ:
        sum.object();
        yyjson_obj_foreach(value, i, count, name, item) { sum.name(string(name)); visit(item, sum); }
        break;
      default: sum.number(number(value));
    }
  }
};

// The raw mode cannot fill typed values from its tree without converting the numbers itself.
struct RawDriver {
  using Tree = Document;
  Driver driver;
  explicit RawDriver(const std::string& library) : driver(library) {}
  Tree read(std::string_view text) { return driver.read(text); }
  Text write(const Tree& tree, bool indented) { return driver.write(tree, indented); }
  std::string lookup(std::string_view text, const std::string& pointer) { return driver.lookup(text, pointer); }
  Text update(std::string_view text, const std::string& pointer, std::string_view value) { return driver.update(text, pointer, value); }
  template <class Visitor> void visit(const Tree& tree, Visitor& sum) { driver.visit(tree, sum); }
};

int main(int argc, char** argv) {
  if (argc > 1 && argv[1] == std::string("yyjson-raw")) return run<RawDriver>(argc, argv);
  return run<Driver>(argc, argv);
}
