// The types of the typed tasks.
#pragma once

#include <array>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <variant>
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

// The fields that are left out when they are absent end with `?` in `lean/Harness.lean`; the others are written as null.

struct Address {
  std::string street, city, postcode;
  std::optional<std::string> region;  // left out
  std::string country;
};
struct Customer {
  uint64_t id;
  std::string name;
  std::optional<std::string> email;
  std::optional<std::string> phone;  // left out
  Address address;
};
struct Item {
  std::string sku, title;
  uint64_t quantity;
  double unitPrice;
  std::optional<double> discount;  // left out
  std::optional<std::string> note;
};
struct Order {
  uint64_t id;
  std::string createdAt, status;
  Customer customer;
  std::optional<Address> shippingAddress;  // left out
  std::vector<Item> items;
  double total;
  std::optional<std::string> coupon;
  bool gift;
};

struct Product {
  uint64_t id;
  std::string sku, title, subtitle, description, brand, category, barcode, color;
  double price, cost, taxRate, weight, width, height, rating;
  uint64_t reviewCount;
  int64_t stock;
  uint64_t reserved, supplierId;
  bool active, featured;
  std::vector<std::string> tags;
  std::string createdAt, updatedAt;
};

struct View {
  std::string page;
  std::optional<std::string> referrer;
  double seconds;
  int64_t offset;
};
struct Login {
  std::string method;
  bool remember;
};
struct Logout {};
struct Purchase {
  uint64_t orderId;
  double amount;
  std::vector<std::string> skus;
};
struct Comment {
  std::string text;
};
// In JSON `"logout"`, `{"comment":"..."}`, and for the others an object with the name and an object of the fields.
using Action = std::variant<View, Login, Logout, Purchase, Comment>;
struct Event {
  uint64_t id;
  std::string time, user, session;
  Action action;
};
