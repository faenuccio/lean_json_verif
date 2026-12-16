// nlohmann/json, used as its documentation shows.
#include <nlohmann/json.hpp>

#include "harness.hpp"

using nlohmann::json;

namespace nlohmann {
// Version 3.12.0 converts std::optional only on request; this is its documented way for other types.
template <> struct adl_serializer<std::optional<std::string>> {
  static void to_json(json& j, const std::optional<std::string>& value) { if (value) j = *value; else j = nullptr; }
  static void from_json(const json& j, std::optional<std::string>& value) { if (j.is_null()) value.reset(); else value = j.get<std::string>(); }
};
}  // namespace nlohmann

NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE(Record, id, name, email, active, score, tags)
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE(Geometry, type, coordinates)
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE(Properties, name)
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE(Feature, type, properties, geometry)
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE(Canada, type, features)

struct Driver {
  using Tree = json;

  explicit Driver(const std::string&) {}
  Tree read(std::string_view text) { return json::parse(text); }
  bool validate(std::string_view text) { return json::accept(text); }
  std::string write(const Tree& tree, bool indented) { return tree.dump(indented ? 4 : -1); }
  std::string lookup(std::string_view text, const std::string& pointer) {
    return json::parse(text).at(json::json_pointer(pointer)).get<std::string>();
  }
  std::string update(std::string_view text, const std::string& pointer, std::string_view value) {
    json tree = json::parse(text);
    tree.at(json::json_pointer(pointer)) = value;
    return tree.dump();
  }
  template <class T> T read_typed(std::string_view text) { return json::parse(text).get<T>(); }
  template <class T> std::string write_typed(const T& value) { return json(value).dump(); }

  template <class Visitor> void visit(const Tree& tree, Visitor& sum) {
    switch (tree.type()) {
      case json::value_t::null: sum.null(); break;
      case json::value_t::boolean: sum.boolean(tree.get<bool>()); break;
      case json::value_t::string: sum.string(tree.get_ref<const std::string&>()); break;
      case json::value_t::array:
        sum.array();
        for (auto& element : tree) visit(element, sum);
        break;
      case json::value_t::object:
        sum.object();
        for (auto& [name, value] : tree.items()) { sum.name(name); visit(value, sum); }
        break;
      default: sum.number(tree.get<double>());
    }
  }
};

int main(int argc, char** argv) { return run<Driver>(argc, argv); }
