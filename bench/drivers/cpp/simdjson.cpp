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
  ondemand::value email;
  if (auto error = object["email"].get(email); !error) {
    if (!email.is_null()) record.email = std::string_view(email);
  } else if (error != NO_SUCH_FIELD) {
    throw simdjson_error(error);
  }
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
        if (i != 2) throw std::runtime_error("two coordinates expected");
      }
    }
  }
}

// The types with optional fields and alternatives. `for_each` with names takes the members in any order and passes over others. Each
// value is read with the function for its type.
static error_code take(ondemand::value value, std::string& text) {
  std::string_view view;
  SIMDJSON_TRY(value.get_string().get(view));
  text.assign(view);
  return SUCCESS;
}
static error_code take(ondemand::value value, uint64_t& number) { return value.get_uint64().get(number); }
static error_code take(ondemand::value value, int64_t& number) { return value.get_int64().get(number); }
static error_code take(ondemand::value value, double& number) { return value.get_double().get(number); }
static error_code take(ondemand::value value, bool& truth) { return value.get_bool().get(truth); }
template <class T> static error_code take(ondemand::value value, std::optional<T>& field);
template <class T> static error_code take(ondemand::value value, std::vector<T>& values);

template <constevalutil::fixed_string... names, class... T> static error_code read_fields(ondemand::value value, T&... fields) {
  size_t optional = 0;  // how many optional fields are there
  auto into = [&]<class F>(F& field) {
    return [&](ondemand::value member) -> error_code {
      if constexpr (concepts::optional_type<F>) optional++;
      return take(member, field);
    };
  };
  ondemand::object object;
  SIMDJSON_TRY(value.get_object().get(object));
  auto found = object.for_each<names...>(into(fields)...);
  if (found.error) return found.error;
  constexpr size_t required = (size_t(!concepts::optional_type<T>) + ...);
  return found.matched_count - optional == required ? SUCCESS : NO_SUCH_FIELD;
}
static error_code take(ondemand::value value, Address& a) {
  return read_fields<"street", "city", "postcode", "region", "country">(value, a.street, a.city, a.postcode, a.region, a.country);
}
static error_code take(ondemand::value value, Customer& c) {
  return read_fields<"id", "name", "email", "phone", "address">(value, c.id, c.name, c.email, c.phone, c.address);
}
static error_code take(ondemand::value value, Item& i) {
  return read_fields<"sku", "title", "quantity", "unitPrice", "discount", "note">(value, i.sku, i.title, i.quantity, i.unitPrice, i.discount, i.note);
}
static error_code take(ondemand::value value, Order& o) {
  return read_fields<"id", "createdAt", "status", "customer", "shippingAddress", "items", "total", "coupon", "gift">(
      value, o.id, o.createdAt, o.status, o.customer, o.shippingAddress, o.items, o.total, o.coupon, o.gift);
}
static error_code take(ondemand::value value, Product& p) {
  return read_fields<"id", "sku", "title", "subtitle", "description", "brand", "category", "barcode", "color", "price", "cost", "taxRate",
      "weight", "width", "height", "rating", "reviewCount", "stock", "reserved", "supplierId", "active", "featured", "tags",
      "createdAt", "updatedAt">(
      value, p.id, p.sku, p.title, p.subtitle, p.description, p.brand, p.category, p.barcode, p.color, p.price, p.cost, p.taxRate, p.weight, p.width,
      p.height, p.rating, p.reviewCount, p.stock, p.reserved, p.supplierId, p.active, p.featured, p.tags, p.createdAt, p.updatedAt);
}
static error_code take(ondemand::value value, View& v) {
  return read_fields<"page", "referrer", "seconds", "offset">(value, v.page, v.referrer, v.seconds, v.offset);
}
static error_code take(ondemand::value value, Login& l) {
  return read_fields<"method", "remember">(value, l.method, l.remember);
}
static error_code take(ondemand::value value, Purchase& p) {
  return read_fields<"orderId", "amount", "skus">(value, p.orderId, p.amount, p.skus);
}
static error_code take(ondemand::value value, Action& action) {
  ondemand::json_type type;
  SIMDJSON_TRY(value.type().get(type));
  if (type == ondemand::json_type::string) {
    std::string_view kind;
    SIMDJSON_TRY(value.get_string().get(kind));
    action.emplace<Logout>();
    return kind == "logout" ? SUCCESS : INCORRECT_TYPE;
  }
  ondemand::object object;
  SIMDJSON_TRY(value.get_object().get(object));
  size_t count = 0;
  for (auto member : object) {
    std::string_view kind;
    ondemand::value content;
    SIMDJSON_TRY(member.escaped_key().get(kind));
    SIMDJSON_TRY(member.value().get(content));
    if (count++ > 0) return INCORRECT_TYPE;
    error_code error;
    if (kind == "view") error = take(content, action.emplace<View>());
    else if (kind == "login") error = take(content, action.emplace<Login>());
    else if (kind == "purchase") error = take(content, action.emplace<Purchase>());
    else if (kind == "comment") error = take(content, action.emplace<Comment>().text);
    else return INCORRECT_TYPE;
    if (error) return error;
  }
  return count == 1 ? SUCCESS : INCORRECT_TYPE;
}
static error_code take(ondemand::value value, Event& e) {
  return read_fields<"id", "time", "user", "session", "action">(value, e.id, e.time, e.user, e.session, e.action);
}
template <class T> static error_code take(ondemand::value value, std::optional<T>& field) {
  bool null;
  SIMDJSON_TRY(value.is_null().get(null));
  if (!null) return take(value, field.emplace());
  field.reset();
  return SUCCESS;
}
template <class Array, class T> static error_code take_all(Array array, std::vector<T>& values) {
  for (auto item : array) {
    ondemand::value value;
    SIMDJSON_TRY(item.get(value));
    SIMDJSON_TRY(take(value, values.emplace_back()));
  }
  return SUCCESS;
}
template <class T> static error_code take(ondemand::value value, std::vector<T>& values) {
  ondemand::array array;
  SIMDJSON_TRY(value.get_array().get(array));
  return take_all(array, values);
}
template <class T> static void fill(ondemand::document& document, std::vector<T>& values) {
  if (auto error = take_all(document.get_array().value(), values)) throw simdjson_error(error);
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
// `append_key_value` takes its argument by value, so a string is given as a view.
static void put(Builder& out, const Record& record) {
  out.start_object();
  out.append_key_value<"id">(record.id);
  out.append_comma();
  out.append_key_value<"name">(std::string_view(record.name));
  out.append_comma();
  if (record.email) out.append_key_value<"email">(std::string_view(*record.email)); else out.append_raw("\"email\":null");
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
  out.append_key_value<"type">(std::string_view(canada.type));
  out.append_raw(",\"features\":");
  list(out, canada.features, [&](const Feature& feature) {
    out.start_object();
    out.append_key_value<"type">(std::string_view(feature.type));
    out.append_raw(",\"properties\":{");
    out.append_key_value<"name">(std::string_view(feature.properties.name));
    out.append_raw("},\"geometry\":{");
    out.append_key_value<"type">(std::string_view(feature.geometry.type));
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

template <class T> requires requires(Builder& out, const T& value) { out.append(value); } static void put(Builder& out, const T& value) {
  out.append(value);
}
template <class T> requires std::is_class_v<T> && (!std::is_same_v<T, std::string>) static void put(Builder& out, const std::vector<T>& values);
struct NewObject {
  Builder& out;
  bool first = true;
  explicit NewObject(Builder& out) : out(out) { out.start_object(); }
  ~NewObject() { out.end_object(); }
  template <constevalutil::fixed_string name, class T> NewObject& add(const T& field) {
    if (!first) out.append_comma();
    first = false;
    out.escape_and_append_with_quotes<name>();
    out.append_colon();
    put(out, field);
    return *this;
  }
  // A field that is left out when it is absent.
  template <constevalutil::fixed_string name, class T> NewObject& present(const std::optional<T>& field) {
    return field ? add<name>(*field) : *this;
  }
};
static void put(Builder& out, const Address& a) {
  NewObject(out).add<"street">(a.street).add<"city">(a.city).add<"postcode">(a.postcode).present<"region">(a.region).add<"country">(a.country);
}
static void put(Builder& out, const Customer& c) {
  NewObject(out).add<"id">(c.id).add<"name">(c.name).add<"email">(c.email).present<"phone">(c.phone).add<"address">(c.address);
}
static void put(Builder& out, const Item& i) {
  NewObject(out).add<"sku">(i.sku).add<"title">(i.title).add<"quantity">(i.quantity).add<"unitPrice">(i.unitPrice)
      .present<"discount">(i.discount).add<"note">(i.note);
}
static void put(Builder& out, const Order& o) {
  NewObject(out).add<"id">(o.id).add<"createdAt">(o.createdAt).add<"status">(o.status).add<"customer">(o.customer)
      .present<"shippingAddress">(o.shippingAddress).add<"items">(o.items).add<"total">(o.total).add<"coupon">(o.coupon).add<"gift">(o.gift);
}
static void put(Builder& out, const Product& p) {
  NewObject(out).add<"id">(p.id).add<"sku">(p.sku).add<"title">(p.title).add<"subtitle">(p.subtitle).add<"description">(p.description)
      .add<"brand">(p.brand).add<"category">(p.category).add<"barcode">(p.barcode).add<"color">(p.color)
      .add<"price">(p.price).add<"cost">(p.cost).add<"taxRate">(p.taxRate).add<"weight">(p.weight).add<"width">(p.width)
      .add<"height">(p.height).add<"rating">(p.rating).add<"reviewCount">(p.reviewCount).add<"stock">(p.stock)
      .add<"reserved">(p.reserved).add<"supplierId">(p.supplierId).add<"active">(p.active).add<"featured">(p.featured)
      .add<"tags">(p.tags).add<"createdAt">(p.createdAt).add<"updatedAt">(p.updatedAt);
}
static void put(Builder& out, const View& v) {
  NewObject(out).add<"page">(v.page).add<"referrer">(v.referrer).add<"seconds">(v.seconds).add<"offset">(v.offset);
}
static void put(Builder& out, const Login& l) { NewObject(out).add<"method">(l.method).add<"remember">(l.remember); }
static void put(Builder& out, const Purchase& p) { NewObject(out).add<"orderId">(p.orderId).add<"amount">(p.amount).add<"skus">(p.skus); }
static void put(Builder& out, const Action& action) {
  if (auto view = std::get_if<View>(&action)) NewObject(out).add<"view">(*view);
  else if (auto login = std::get_if<Login>(&action)) NewObject(out).add<"login">(*login);
  else if (auto purchase = std::get_if<Purchase>(&action)) NewObject(out).add<"purchase">(*purchase);
  else if (auto comment = std::get_if<Comment>(&action)) NewObject(out).add<"comment">(comment->text);
  else out.append_raw("\"logout\"");
}
static void put(Builder& out, const Event& e) {
  NewObject(out).add<"id">(e.id).add<"time">(e.time).add<"user">(e.user).add<"session">(e.session).add<"action">(e.action);
}
template <class T> requires std::is_class_v<T> && (!std::is_same_v<T, std::string>) static void put(Builder& out, const std::vector<T>& values) {
  list(out, values, [&](const T& value) { put(out, value); });
}

struct Driver {
  // A tree lives in its parser, so each tree that is kept needs a parser of its own.
  struct Tree {
    std::unique_ptr<dom::parser> owner;
    dom::element root;
  };
  bool bigint;
  static constexpr bool simple_types = true, rich_types = true;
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
