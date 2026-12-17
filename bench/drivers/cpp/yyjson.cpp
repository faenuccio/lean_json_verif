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

// The other types. Every function refuses a value of another type, also the null pointer of an absent field.
static void fill(yyjson_val* value, std::string& text) { text = string(value); }
static void fill(yyjson_val* value, bool& truth) {
  if (!yyjson_is_bool(value)) throw std::runtime_error("a boolean expected");
  truth = unsafe_yyjson_get_bool(value);
}
static void fill(yyjson_val* value, double& number) {
  if (!yyjson_is_num(value)) throw std::runtime_error("a number expected");
  number = yyjson_get_num(value);
}
static void fill(yyjson_val* value, uint64_t& number) {
  if (!yyjson_is_uint(value)) throw std::runtime_error("a natural number expected");
  number = unsafe_yyjson_get_uint(value);
}
static void fill(yyjson_val* value, int64_t& number) {
  if (!yyjson_is_int(value) || (yyjson_is_uint(value) && unsafe_yyjson_get_uint(value) > INT64_MAX)) throw std::runtime_error("an integer expected");
  number = unsafe_yyjson_get_sint(value);
}
template <class T> static void fill(yyjson_val* value, std::vector<T>& values);

// The fields of an object. The iterator is what yyjson recommends for names whose order is known: it begins to search after
// the one found last, and finds them in any order.
struct Object {
  yyjson_obj_iter members;
  explicit Object(yyjson_val* value) {
    if (!yyjson_obj_iter_init(value, &members)) throw std::runtime_error("an object expected");
  }
  template <class T> Object& operator()(const char* name, T& field) {
    fill(yyjson_obj_iter_get(&members, name), field);
    return *this;
  }
  template <class T> Object& operator()(const char* name, std::optional<T>& field) {
    yyjson_val* value = yyjson_obj_iter_get(&members, name);
    if (value && !yyjson_is_null(value)) fill(value, field.emplace());
    return *this;
  }
};
static void fill(yyjson_val* value, Address& a) {
  Object(value)("street", a.street)("city", a.city)("postcode", a.postcode)("region", a.region)("country", a.country);
}
static void fill(yyjson_val* value, Customer& c) {
  Object(value)("id", c.id)("name", c.name)("email", c.email)("phone", c.phone)("address", c.address);
}
static void fill(yyjson_val* value, Item& i) {
  Object(value)("sku", i.sku)("title", i.title)("quantity", i.quantity)("unitPrice", i.unitPrice)("discount", i.discount)("note", i.note);
}
static void fill(yyjson_val* value, Order& o) {
  Object(value)("id", o.id)("createdAt", o.createdAt)("status", o.status)("customer", o.customer)("shippingAddress", o.shippingAddress)(
      "items", o.items)("total", o.total)("coupon", o.coupon)("gift", o.gift);
}
static void fill(yyjson_val* value, Product& p) {
  Object(value)("id", p.id)("sku", p.sku)("title", p.title)("subtitle", p.subtitle)("description", p.description)("brand", p.brand)(
      "category", p.category)("barcode", p.barcode)("color", p.color)("price", p.price)("cost", p.cost)("taxRate", p.taxRate)(
      "weight", p.weight)("width", p.width)("height", p.height)("rating", p.rating)("reviewCount", p.reviewCount)("stock", p.stock)(
      "reserved", p.reserved)("supplierId", p.supplierId)("active", p.active)("featured", p.featured)("tags", p.tags)(
      "createdAt", p.createdAt)("updatedAt", p.updatedAt);
}
static void fill(yyjson_val* value, View& v) {
  Object(value)("page", v.page)("referrer", v.referrer)("seconds", v.seconds)("offset", v.offset);
}
static void fill(yyjson_val* value, Login& l) { Object(value)("method", l.method)("remember", l.remember); }
static void fill(yyjson_val* value, Purchase& p) { Object(value)("orderId", p.orderId)("amount", p.amount)("skus", p.skus); }
static void fill(yyjson_val* value, Action& action) {
  if (yyjson_equals_str(value, "logout")) { action.emplace<Logout>(); return; }
  if (!yyjson_is_obj(value) || yyjson_obj_size(value) != 1) throw std::runtime_error("one kind of action expected");
  yyjson_val *kind = unsafe_yyjson_get_first(value), *content = yyjson_obj_iter_get_val(kind);
  if (yyjson_equals_str(kind, "view")) fill(content, action.emplace<View>());
  else if (yyjson_equals_str(kind, "login")) fill(content, action.emplace<Login>());
  else if (yyjson_equals_str(kind, "purchase")) fill(content, action.emplace<Purchase>());
  else if (yyjson_equals_str(kind, "comment")) fill(content, action.emplace<Comment>().text);
  else throw std::runtime_error("unknown kind of action");
}
static void fill(yyjson_val* value, Event& e) {
  Object(value)("id", e.id)("time", e.time)("user", e.user)("session", e.session)("action", e.action);
}
template <class T> static void fill(yyjson_val* value, std::vector<T>& values) {
  if (!yyjson_is_arr(value)) throw std::runtime_error("an array expected");
  size_t i, count;
  yyjson_val* item;
  values.reserve(yyjson_arr_size(value));
  yyjson_arr_foreach(value, i, count, item) fill(item, values.emplace_back());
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

static yyjson_mut_val* build(yyjson_mut_doc* doc, const std::string& text) { return string(doc, text); }
static yyjson_mut_val* build(yyjson_mut_doc* doc, bool value) { return yyjson_mut_bool(doc, value); }
static yyjson_mut_val* build(yyjson_mut_doc* doc, double value) { return yyjson_mut_real(doc, value); }
static yyjson_mut_val* build(yyjson_mut_doc* doc, uint64_t value) { return yyjson_mut_uint(doc, value); }
static yyjson_mut_val* build(yyjson_mut_doc* doc, int64_t value) { return yyjson_mut_sint(doc, value); }
template <class T> static yyjson_mut_val* build(yyjson_mut_doc* doc, const std::vector<T>& values);

struct NewObject {
  yyjson_mut_doc* doc;
  yyjson_mut_val* object;
  explicit NewObject(yyjson_mut_doc* doc) : doc(doc), object(yyjson_mut_obj(doc)) {}
  template <class T> NewObject& operator()(const char* name, const T& field) {
    yyjson_mut_obj_add_val(doc, object, name, build(doc, field));
    return *this;
  }
  template <class T> NewObject& operator()(const char* name, const std::optional<T>& field) {
    yyjson_mut_obj_add_val(doc, object, name, field ? build(doc, *field) : yyjson_mut_null(doc));
    return *this;
  }
  // A field that is left out when it is absent.
  template <class T> NewObject& present(const char* name, const std::optional<T>& field) { return field ? (*this)(name, *field) : *this; }
};
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Address& a) {
  return NewObject(doc)("street", a.street)("city", a.city)("postcode", a.postcode).present("region", a.region)("country", a.country).object;
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Customer& c) {
  return NewObject(doc)("id", c.id)("name", c.name)("email", c.email).present("phone", c.phone)("address", c.address).object;
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Item& i) {
  return NewObject(doc)("sku", i.sku)("title", i.title)("quantity", i.quantity)("unitPrice", i.unitPrice)
      .present("discount", i.discount)("note", i.note).object;
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Order& o) {
  return NewObject(doc)("id", o.id)("createdAt", o.createdAt)("status", o.status)("customer", o.customer)
      .present("shippingAddress", o.shippingAddress)("items", o.items)("total", o.total)("coupon", o.coupon)("gift", o.gift).object;
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Product& p) {
  return NewObject(doc)("id", p.id)("sku", p.sku)("title", p.title)("subtitle", p.subtitle)("description", p.description)("brand", p.brand)(
      "category", p.category)("barcode", p.barcode)("color", p.color)("price", p.price)("cost", p.cost)("taxRate", p.taxRate)(
      "weight", p.weight)("width", p.width)("height", p.height)("rating", p.rating)("reviewCount", p.reviewCount)("stock", p.stock)(
      "reserved", p.reserved)("supplierId", p.supplierId)("active", p.active)("featured", p.featured)("tags", p.tags)(
      "createdAt", p.createdAt)("updatedAt", p.updatedAt).object;
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const View& v) {
  return NewObject(doc)("page", v.page)("referrer", v.referrer)("seconds", v.seconds)("offset", v.offset).object;
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Login& l) { return NewObject(doc)("method", l.method)("remember", l.remember).object; }
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Purchase& p) {
  return NewObject(doc)("orderId", p.orderId)("amount", p.amount)("skus", p.skus).object;
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Action& action) {
  if (auto view = std::get_if<View>(&action)) return NewObject(doc)("view", *view).object;
  if (auto login = std::get_if<Login>(&action)) return NewObject(doc)("login", *login).object;
  if (auto purchase = std::get_if<Purchase>(&action)) return NewObject(doc)("purchase", *purchase).object;
  if (auto comment = std::get_if<Comment>(&action)) return NewObject(doc)("comment", comment->text).object;
  return yyjson_mut_str(doc, "logout");
}
static yyjson_mut_val* build(yyjson_mut_doc* doc, const Event& e) {
  return NewObject(doc)("id", e.id)("time", e.time)("user", e.user)("session", e.session)("action", e.action).object;
}
template <class T> static yyjson_mut_val* build(yyjson_mut_doc* doc, const std::vector<T>& values) {
  yyjson_mut_val* array = yyjson_mut_arr(doc);
  for (auto& value : values) yyjson_mut_arr_append(array, build(doc, value));
  return array;
}

struct Driver {
  using Tree = Document;
  yyjson_read_flag flags;
  static constexpr bool simple_types = true, rich_types = true;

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
