// The types of the typed tasks.
#pragma once

#include <array>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

struct Record {
  uint64_t id;
  std::string name;
  std::optional<std::string> email;
  bool active;
  double score;
  std::vector<std::string> tags;
};

using Ring = std::vector<std::array<double, 2>>;

struct Geometry {
  std::string type;
  std::vector<Ring> coordinates;
};
struct Properties {
  std::string name;
};
struct Feature {
  std::string type;
  Properties properties;
  Geometry geometry;
};
struct Canada {
  std::string type;
  std::vector<Feature> features;
};
