// Jackson: its tree, `JsonNode`, for the generic tasks, and data binding into records for the typed ones, with the defaults
// of Jackson 3 (unknown fields are passed over, text after the value and null for a number or a boolean are refused). A
// field that may not be missing is marked as required; one that is left out when it has no value is written only when it
// has one. The type with alternatives has a reader and a writer of its own, as Jackson has no annotation for its form.
// See ../README.md for the protocol.
//
// The code of Jackson and of this driver is compiled while it runs, so each process warms up before the samples are taken:
// see `warmUp`. The start of the virtual machine is not timed.

import com.fasterxml.jackson.annotation.JsonInclude;
import com.fasterxml.jackson.annotation.JsonProperty;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.function.BiConsumer;
import tools.jackson.core.JacksonException;
import tools.jackson.core.JsonGenerator;
import tools.jackson.core.JsonParser;
import tools.jackson.core.JsonToken;
import tools.jackson.core.type.TypeReference;
import tools.jackson.databind.DeserializationContext;
import tools.jackson.databind.JsonNode;
import tools.jackson.databind.ObjectReader;
import tools.jackson.databind.ObjectWriter;
import tools.jackson.databind.SerializationContext;
import tools.jackson.databind.annotation.JsonDeserialize;
import tools.jackson.databind.annotation.JsonSerialize;
import tools.jackson.databind.deser.std.StdDeserializer;
import tools.jackson.databind.json.JsonMapper;
import tools.jackson.databind.node.ArrayNode;
import tools.jackson.databind.node.JsonNodeFactory;
import tools.jackson.databind.node.ObjectNode;
import tools.jackson.databind.ser.std.StdSerializer;

public final class Driver {
  static final JsonMapper MAPPER = JsonMapper.builder().build();

  /** What a timed call made, so that it cannot be left out. */
  static Object sink;

  // The types of the typed tasks, as in ../cpp/schema.hpp. Integers are `long`, of 64 bits with a sign.

  record Record(
      @JsonProperty(required = true) long id,
      @JsonProperty(required = true) String name,
      String email,
      @JsonProperty(required = true) boolean active,
      @JsonProperty(required = true) double score,
      @JsonProperty(required = true) List<String> tags) {}

  record Properties(@JsonProperty(required = true) String name) {}

  record Geometry(@JsonProperty(required = true) String type, @JsonProperty(required = true) List<List<double[]>> coordinates) {}

  record Feature(
      @JsonProperty(required = true) String type,
      @JsonProperty(required = true) Properties properties,
      @JsonProperty(required = true) Geometry geometry) {}

  record Canada(@JsonProperty(required = true) String type, @JsonProperty(required = true) List<Feature> features) {}

  record Address(
      @JsonProperty(required = true) String street,
      @JsonProperty(required = true) String city,
      @JsonProperty(required = true) String postcode,
      @JsonInclude(JsonInclude.Include.NON_NULL) String region,
      @JsonProperty(required = true) String country) {}

  record Customer(
      @JsonProperty(required = true) long id,
      @JsonProperty(required = true) String name,
      String email,
      @JsonInclude(JsonInclude.Include.NON_NULL) String phone,
      @JsonProperty(required = true) Address address) {}

  record Item(
      @JsonProperty(required = true) String sku,
      @JsonProperty(required = true) String title,
      @JsonProperty(required = true) long quantity,
      @JsonProperty(required = true) double unitPrice,
      @JsonInclude(JsonInclude.Include.NON_NULL) Double discount,
      String note) {}

  record Order(
      @JsonProperty(required = true) long id,
      @JsonProperty(required = true) String createdAt,
      @JsonProperty(required = true) String status,
      @JsonProperty(required = true) Customer customer,
      @JsonInclude(JsonInclude.Include.NON_NULL) Address shippingAddress,
      @JsonProperty(required = true) List<Item> items,
      @JsonProperty(required = true) double total,
      String coupon,
      @JsonProperty(required = true) boolean gift) {}

  record Product(
      @JsonProperty(required = true) long id,
      @JsonProperty(required = true) String sku,
      @JsonProperty(required = true) String title,
      @JsonProperty(required = true) String subtitle,
      @JsonProperty(required = true) String description,
      @JsonProperty(required = true) String brand,
      @JsonProperty(required = true) String category,
      @JsonProperty(required = true) String barcode,
      @JsonProperty(required = true) String color,
      @JsonProperty(required = true) double price,
      @JsonProperty(required = true) double cost,
      @JsonProperty(required = true) double taxRate,
      @JsonProperty(required = true) double weight,
      @JsonProperty(required = true) double width,
      @JsonProperty(required = true) double height,
      @JsonProperty(required = true) double rating,
      @JsonProperty(required = true) long reviewCount,
      @JsonProperty(required = true) long stock,
      @JsonProperty(required = true) long reserved,
      @JsonProperty(required = true) long supplierId,
      @JsonProperty(required = true) boolean active,
      @JsonProperty(required = true) boolean featured,
      @JsonProperty(required = true) List<String> tags,
      @JsonProperty(required = true) String createdAt,
      @JsonProperty(required = true) String updatedAt) {}

  sealed interface Action permits View, Login, Logout, Purchase, Comment {}

  record View(
      @JsonProperty(required = true) String page,
      String referrer,
      @JsonProperty(required = true) double seconds,
      @JsonProperty(required = true) long offset)
      implements Action {}

  record Login(@JsonProperty(required = true) String method, @JsonProperty(required = true) boolean remember) implements Action {}

  record Logout() implements Action {}

  record Purchase(
      @JsonProperty(required = true) long orderId,
      @JsonProperty(required = true) double amount,
      @JsonProperty(required = true) List<String> skus)
      implements Action {}

  record Comment(String text) implements Action {}

  /** The reader and writer are given at the field, not at the type: the records of the alternatives would inherit them. */
  record Event(
      @JsonProperty(required = true) long id,
      @JsonProperty(required = true) String time,
      @JsonProperty(required = true) String user,
      @JsonProperty(required = true) String session,
      @JsonProperty(required = true) @JsonDeserialize(using = ActionReader.class) @JsonSerialize(using = ActionWriter.class)
          Action action) {}

  /** In JSON `"logout"`, `{"comment":"..."}`, and for the others an object with the name and an object of the fields. */
  static final class ActionReader extends StdDeserializer<Action> {
    ActionReader() {
      super(Action.class);
    }

    @Override
    public Action deserialize(JsonParser parser, DeserializationContext context) throws JacksonException {
      if (parser.currentToken() == JsonToken.VALUE_STRING && parser.getString().equals("logout")) return new Logout();
      if (parser.currentToken() != JsonToken.START_OBJECT) return context.reportInputMismatch(this, "not an action");
      String name = parser.nextName();
      if (name == null) return context.reportInputMismatch(this, "an action without a name");
      parser.nextToken();
      Action action =
          switch (name) {
            case "view" -> context.readValue(parser, View.class);
            case "login" -> context.readValue(parser, Login.class);
            case "purchase" -> context.readValue(parser, Purchase.class);
            case "comment" -> {
              if (parser.currentToken() != JsonToken.VALUE_STRING) yield context.reportInputMismatch(this, "a comment is a string");
              yield new Comment(parser.getString());
            }
            default -> context.reportInputMismatch(this, "no such action: " + name);
          };
      if (parser.nextToken() != JsonToken.END_OBJECT) return context.reportInputMismatch(this, "an action has one member");
      return action;
    }
  }

  static final class ActionWriter extends StdSerializer<Action> {
    ActionWriter() {
      super(Action.class);
    }

    @Override
    public void serialize(Action action, JsonGenerator out, SerializationContext context) throws JacksonException {
      switch (action) {
        case Logout logout -> out.writeString("logout");
        case Comment comment -> {
          out.writeStartObject();
          out.writeName("comment");
          out.writeString(comment.text());
          out.writeEndObject();
        }
        case View view -> wrapped(out, context, "view", view);
        case Login login -> wrapped(out, context, "login", login);
        case Purchase purchase -> wrapped(out, context, "purchase", purchase);
      }
    }

    private static void wrapped(JsonGenerator out, SerializationContext context, String name, Object fields) {
      out.writeStartObject();
      out.writeName(name);
      context.writeValue(out, fields);
      out.writeEndObject();
    }
  }

  /** The digest, see ../README.md: sums modulo 2^64, which is how `long` wraps. It is not timed. */
  static final class Digest {
    static final long PRIME = 4294967291L;
    long shape;
    long names;
    long strings;
    long numbers;

    static long hash(String text) {
      byte[] bytes = text.getBytes(StandardCharsets.UTF_8);
      long h = 0;
      for (byte b : bytes) h = (h * 256 + (b & 0xff)) % PRIME;
      return h + bytes.length;
    }

    void nothing() {
      shape += 1;
    }

    void bool(boolean value) {
      shape += value ? 3 : 2;
    }

    void number(double value) {
      shape += 5;
      long bits = Long.remainderUnsigned(Double.doubleToRawLongBits(value), PRIME);
      numbers += bits * bits;
    }

    void string(String text) {
      shape += 7;
      strings += hash(text);
    }

    void array() {
      shape += 11;
    }

    void object() {
      shape += 13;
    }

    void name(String text) {
      names += hash(text);
    }

    String text() {
      return Long.toHexString(shape) + ":" + Long.toHexString(names) + ":" + Long.toHexString(strings) + ":" + Long.toHexString(numbers);
    }

    void tree(JsonNode node) {
      switch (node.getNodeType()) {
        case NULL -> nothing();
        case BOOLEAN -> bool(node.booleanValue());
        case NUMBER -> number(node.isBigInteger() ? node.bigIntegerValue().doubleValue() : node.doubleValue());
        case STRING -> string(node.stringValue());
        case ARRAY -> {
          array();
          for (JsonNode element : node.values()) tree(element);
        }
        case OBJECT -> {
          object();
          for (Map.Entry<String, JsonNode> member : node.properties()) {
            name(member.getKey());
            tree(member.getValue());
          }
        }
        default -> throw new IllegalStateException("not in a tree read from text");
      }
    }

    void record(Record record) {
      object();
      number(record.id());
      string(record.name());
      if (record.email() == null) nothing();
      else string(record.email());
      bool(record.active());
      number(record.score());
      array();
      record.tags().forEach(this::string);
    }

    void canada(Canada canada) {
      for (Feature feature : canada.features())
        for (List<double[]> ring : feature.geometry().coordinates())
          for (double[] point : ring) for (double coordinate : point) number(coordinate);
    }

    /** For the types with optional fields and alternatives, that of the text, names included, without null: a value does not
     * say whether a field was absent or null. */
    void asText(Object value) {
      tree(withoutNull(MAPPER.valueToTree(value)));
    }

    static JsonNode withoutNull(JsonNode node) {
      if (node.isArray()) {
        ArrayNode result = JsonNodeFactory.instance.arrayNode();
        for (JsonNode element : node.values()) result.add(withoutNull(element));
        return result;
      }
      if (node.isObject()) {
        ObjectNode result = JsonNodeFactory.instance.objectNode();
        for (Map.Entry<String, JsonNode> member : node.properties())
          if (!member.getValue().isNull()) result.set(member.getKey(), withoutNull(member.getValue()));
        return result;
      }
      return node;
    }
  }

  /** What `read-use` does with every value: as little as possible, but enough that it must be there. A string is counted in
   * the units of Java, those of UTF-16. */
  static final class Use {
    long values;
    long names;
    long strings;
    long numbers;

    static long touch(String text) {
      int length = text.length();
      return length == 0 ? 0 : length + text.charAt(length - 1);
    }

    void tree(JsonNode node) {
      values++;
      switch (node.getNodeType()) {
        case BOOLEAN -> numbers += node.booleanValue() ? 1 : 0;
        case NUMBER -> {
          if (node.isBigInteger()) numbers += node.bigIntegerValue().longValue();
          else if (node.isIntegralNumber()) numbers += node.longValue();
          else numbers += Double.doubleToRawLongBits(node.doubleValue());
        }
        case STRING -> strings += touch(node.stringValue());
        case ARRAY -> {
          for (JsonNode element : node.values()) tree(element);
        }
        case OBJECT -> {
          for (Map.Entry<String, JsonNode> member : node.properties()) {
            names += touch(member.getKey());
            tree(member.getValue());
          }
        }
        default -> {}
      }
    }
  }

  /** The sums that the compiled drivers report for `read-use`; they count bytes in UTF-8, which is not what is timed. */
  static String useDigest(List<JsonNode> trees) {
    long[] sums = new long[3];
    for (JsonNode tree : trees) useDigest(tree, sums);
    return Long.toHexString(sums[0]) + ":" + Long.toHexString(sums[1]) + ":" + Long.toHexString(sums[2]) + ":0";
  }

  static long touchBytes(String text) {
    byte[] bytes = text.getBytes(StandardCharsets.UTF_8);
    return bytes.length == 0 ? 0 : bytes.length + (bytes[bytes.length - 1] & 0xff);
  }

  static void useDigest(JsonNode node, long[] sums) {
    sums[0]++;
    if (node.isString()) sums[2] += touchBytes(node.stringValue());
    else if (node.isArray()) for (JsonNode element : node.values()) useDigest(element, sums);
    else if (node.isObject())
      for (Map.Entry<String, JsonNode> member : node.properties()) {
        sums[1] += touchBytes(member.getKey());
        useDigest(member.getValue(), sums);
      }
  }

  interface Call {
    long run() throws Exception;
  }

  interface Read<T> {
    T apply(byte[] document) throws Exception;
  }

  interface Write {
    byte[] apply(int i) throws Exception;
  }

  interface Digester {
    String run() throws Exception;
  }

  interface Hold {
    Object run() throws Exception;
  }

  /** A task: one call on every document gives the size of the output. */
  record Task(Call call, Digester digest, Write output, Hold hold) {}

  static <T> Task reading(List<byte[]> documents, Read<T> read, BiConsumer<Digest, T> digest) {
    return new Task(
        () -> {
          for (byte[] document : documents) sink = read.apply(document);
          return 0;
        },
        digest == null
            ? null
            : () -> {
              Digest sum = new Digest();
              for (byte[] document : documents) digest.accept(sum, read.apply(document));
              return sum.text();
            },
        null,
        () -> {
          List<T> values = new ArrayList<>();
          for (byte[] document : documents) values.add(read.apply(document));
          return values;
        });
  }

  static Task writing(int count, Write write) {
    return new Task(
        () -> {
          long size = 0;
          for (int i = 0; i < count; i++) {
            byte[] text = write.apply(i);
            sink = text;
            size += text.length;
          }
          return size;
        },
        null,
        write,
        () -> {
          List<byte[]> texts = new ArrayList<>();
          for (int i = 0; i < count; i++) texts.add(write.apply(i));
          return texts;
        });
  }

  static JsonNode parse(byte[] document) {
    return MAPPER.readTree(document);
  }

  /** Check the text without building anything: the parser goes through its tokens. */
  static boolean validate(byte[] document) {
    try (JsonParser parser = MAPPER.createParser(document)) {
      if (parser.nextToken() == null) throw new IllegalArgumentException("no value");
      parser.skipChildren();
      if (parser.nextToken() != null) throw new IllegalArgumentException("text after the value");
    }
    return true;
  }

  static String find(JsonNode tree, String pointer) {
    JsonNode found = tree.at(pointer);
    if (!found.isString()) throw new IllegalArgumentException("no string at " + pointer);
    return found.stringValue();
  }

  static byte[] change(byte[] document, String pointer) {
    JsonNode tree = parse(document);
    int slash = pointer.lastIndexOf('/');
    JsonNode container = tree.at(pointer.substring(0, slash));
    String key = pointer.substring(slash + 1);
    // A value is replaced; none is added.
    if (container instanceof ObjectNode object && object.has(key)) object.put(key, "changed");
    else if (container instanceof ArrayNode array) array.set(Integer.parseInt(key), "changed"); // refuses an index beyond the end
    else throw new IllegalArgumentException("no such place: " + pointer);
    return MAPPER.writeValueAsBytes(tree);
  }

  static <T> Task typed(String task, List<byte[]> documents, TypeReference<T> type, BiConsumer<Digest, T> digest) throws Exception {
    ObjectReader reader = MAPPER.readerFor(type);
    Read<T> read = reader::readValue;
    if (task.equals("read-typed")) return reading(documents, read, digest);
    ObjectWriter writer = MAPPER.writerFor(type);
    List<T> values = new ArrayList<>();
    for (byte[] document : documents) values.add(read.apply(document));
    return writing(documents.size(), i -> writer.writeValueAsBytes(values.get(i)));
  }

  static <T> BiConsumer<Digest, List<T>> list(BiConsumer<Digest, T> each) {
    return (sum, values) -> {
      sum.array();
      for (T value : values) each.accept(sum, value);
    };
  }

  static long useAll(List<byte[]> documents) {
    Use sum = new Use();
    for (byte[] document : documents) sum.tree(parse(document));
    return sum.values + sum.names + sum.strings + sum.numbers;
  }

  /** The task, or null if the library does not have it. Throws if a writing task cannot read its input. */
  static Task makeTask(String task, List<byte[]> documents, String schema, String pointer) throws Exception {
    int count = documents.size();
    switch (task) {
      case "validate":
        return reading(documents, Driver::validate, null);
      case "read":
        return reading(documents, Driver::parse, Digest::tree);
      case "read-use":
        return new Task(
            () -> {
              sink = useAll(documents);
              return 0;
            },
            () -> useDigest(documents.stream().map(Driver::parse).toList()),
            null,
            () -> {
              List<JsonNode> trees = documents.stream().map(Driver::parse).toList();
              Use sum = new Use();
              trees.forEach(sum::tree);
              sink = sum;
              return trees;
            });
      case "lookup":
        return reading(documents, document -> find(parse(document), pointer), Digest::string);
      case "update":
        return writing(count, i -> change(documents.get(i), pointer));
      case "write", "write-indented": {
        List<JsonNode> trees = new ArrayList<>();
        for (byte[] document : documents) trees.add(parse(document));
        ObjectWriter writer = task.equals("write") ? MAPPER.writer() : MAPPER.writerWithDefaultPrettyPrinter();
        return writing(count, i -> writer.writeValueAsBytes(trees.get(i)));
      }
      case "read-typed", "write-typed":
        return switch (schema) {
          case "records" -> typed(task, documents, new TypeReference<List<Record>>() {}, list(Digest::record));
          case "record" -> typed(task, documents, new TypeReference<Record>() {}, Digest::record);
          case "canada" -> typed(task, documents, new TypeReference<Canada>() {}, Digest::canada);
          case "naturals" -> typed(task, documents, new TypeReference<List<Long>>() {}, list((sum, n) -> sum.number(n)));
          case "floats" -> typed(task, documents, new TypeReference<List<Double>>() {}, list(Digest::number));
          case "strings" -> typed(task, documents, new TypeReference<List<String>>() {}, list(Digest::string));
          case "map" -> typed(task, documents, new TypeReference<Map<String, Long>>() {}, (sum, map) -> {
            sum.object();
            map.forEach((name, value) -> {
              sum.name(name);
              sum.number(value);
            });
          });
          case "orders" -> typed(task, documents, new TypeReference<List<Order>>() {}, Digest::asText);
          case "products" -> typed(task, documents, new TypeReference<List<Product>>() {}, Digest::asText);
          case "events" -> typed(task, documents, new TypeReference<List<Event>>() {}, Digest::asText);
          default -> null;
        };
      default:
        return null;
    }
  }

  /** A field of /proc/self/status, in kB. */
  static long memory(String field) {
    try {
      for (String line : Files.readAllLines(Path.of("/proc/self/status")))
        if (line.startsWith(field)) return Long.parseLong(line.substring(field.length()).trim().split("\\s+")[0]);
    } catch (IOException error) {
      // not on Linux
    }
    return 0;
  }

  static void clearRefs() {
    try {
      Files.writeString(Path.of("/proc/self/clear_refs"), "5"); // start the peak afresh
    } catch (IOException error) {
      // not allowed
    }
  }

  /** How often this process needed a new page of memory from the system: field 10 of /proc/self/stat. */
  static long pageFaults() {
    try {
      String stat = Files.readString(Path.of("/proc/self/stat"));
      return Long.parseLong(stat.substring(stat.lastIndexOf(')') + 2).split(" ")[7]);
    } catch (IOException error) {
      return 0;
    }
  }

  /** A rejection: anything that Jackson or the driver throws, and a stack that overflows; not the lack of memory. */
  static boolean rejected(Throwable error) {
    return error instanceof Exception || error instanceof StackOverflowError;
  }

  /** The duration of `calls` calls, in nanoseconds. A rejection is timed like a success. */
  static double time(Call call, long calls) {
    long start = System.nanoTime();
    for (long i = 0; i < calls; i++) {
      try {
        sink = call.run();
      } catch (Throwable error) {
        if (!rejected(error)) throw sneaky(error);
      }
    }
    return System.nanoTime() - start;
  }

  @SuppressWarnings("unchecked")
  static <E extends Throwable> RuntimeException sneaky(Throwable error) throws E {
    throw (E) error;
  }

  /** Calls before the samples, until the time of a call stops falling: at least 1 second, at most 5, in windows of at least
   * 100 ms; the compilers of the virtual machine work meanwhile. The time of a call at the end. Not when a call takes more
   * than 2 seconds; nor with a fixed batch, whose number of calls must not depend on the time (see `counters.py`); nor when
   * the suite sets BENCH_WARM_UP=0, as it does for the adversarial inputs, whose processes have a short limit of time. */
  static final double WARM_LEAST = 1e9;
  static final double WARM_MOST = 5e9;
  static final double WINDOW = 1e8;

  static double warmUp(Call call, double first) {
    double spent = 0;
    double each = Math.max(first, 1);
    double best = Double.POSITIVE_INFINITY;
    while (spent < WARM_MOST) {
      long calls = Math.max(1, (long) (WINDOW / each));
      double total = time(call, calls);
      spent += total;
      each = Math.max(total / calls, 1);
      if (spent >= WARM_LEAST && each > best * 0.98) break;
      best = Math.min(best, each);
    }
    return each;
  }

  static String clean(String note) {
    StringBuilder text = new StringBuilder();
    for (char c : note.toCharArray()) {
      if (text.length() >= 150) break;
      text.append(c == '"' || c == '\\' || c < ' ' || c > '~' ? ' ' : c);
    }
    return text.toString();
  }

  static String describe(Throwable error) {
    return clean(error.getClass().getSimpleName() + ": " + error.getMessage());
  }

  static String measure(String name, Task task, long samples, double least, long fixed, boolean wantDigest, String target, int count)
      throws Throwable {
    String status = "ok";
    String note = "";
    long batch = fixed > 0 ? fixed : 1;
    long written = 0;
    clearRefs();
    long before = memory("VmRSS:");
    long start = System.nanoTime();
    try {
      written = task.call().run();
    } catch (Throwable error) {
      if (!rejected(error)) throw error;
      status = "rejected";
      note = describe(error);
    }
    double first = System.nanoTime() - start;
    long peak = memory("VmHWM:");
    if (fixed == 0) samples = first > 10e9 ? 0 : first > 2e9 ? Math.min(samples, 3) : samples;
    // After a warm-up, the batch is set from the time of a warm call, not from the cold first one.
    boolean warm = samples > 0 && fixed == 0 && first <= 2e9 && !"0".equals(System.getenv("BENCH_WARM_UP"));
    double estimate = warm ? warmUp(task.call(), first) : first;
    if (samples > 0 && least > 0 && estimate < least) {
      // The first call is slow, so the size of a batch is set from later ones.
      double each = estimate;
      for (int i = 0; i < 6; i++) {
        batch = (long) (least / Math.max(each, 1)) + 1;
        double total = time(task.call(), batch);
        each = total / batch;
        if (total >= least * 0.8) break;
      }
    }
    long faultsBefore = pageFaults();
    List<String> times = new ArrayList<>();
    for (long i = 0; i < samples; i++) times.add(String.format(Locale.ROOT, "%.1f", time(task.call(), batch) / batch));
    double faults = samples > 0 ? (double) (pageFaults() - faultsBefore) / (samples * batch) : 0;
    String digest = "";
    if (status.equals("ok") && wantDigest && task.digest() != null) digest = task.digest().run();
    if (status.equals("ok") && !target.equals("-") && task.output() != null) {
      try (var out = Files.newOutputStream(Path.of(target))) {
        for (int i = 0; i < count; i++) {
          out.write(task.output().apply(i));
          out.write('\n');
        }
      }
    }
    return String.format(
        Locale.ROOT,
        "{\"task\":\"%s\",\"status\":\"%s\",\"note\":\"%s\",\"batch\":%d,\"first_ns\":%.0f,\"samples_ns\":[%s],\"faults\":%.1f,"
            + "\"out_bytes\":%d,\"rss_before_kb\":%d,\"rss_peak_kb\":%d,\"digest\":\"%s\"}",
        name, status, note, batch, first, String.join(",", times), faults, written, before, peak, digest);
  }

  /** Give free memory back as far as the collector does; the bytes in use in its heap, and the memory that the process has. */
  static long[] settle() {
    System.gc();
    System.gc();
    Runtime runtime = Runtime.getRuntime();
    return new long[] {runtime.totalMemory() - runtime.freeMemory(), memory("VmRSS:")};
  }

  /** The memory that one operation needs, and that its result keeps. */
  static String measureMemory(String name, List<byte[]> documents, String schema, String pointer) {
    Task task;
    try {
      task = makeTask(name, documents, schema, pointer);
    } catch (Throwable error) {
      if (!rejected(error)) throw sneaky(error);
      return String.format("{\"task\":\"%s\",\"status\":\"rejected\",\"note\":\"input: %s\"}", name, describe(error));
    }
    if (task == null) return String.format("{\"task\":\"%s\",\"status\":\"unsupported\"}", name);
    long[] before = settle();
    clearRefs();
    String status = "ok";
    String note = "";
    Object result = null;
    try {
      result = task.hold().run();
    } catch (Throwable error) {
      if (!rejected(error)) throw sneaky(error);
      status = "rejected";
      note = describe(error);
    }
    long peak = memory("VmHWM:");
    long[] after = settle();
    sink = result;
    return String.format(
        Locale.ROOT,
        "{\"task\":\"%s\",\"status\":\"%s\",\"note\":\"%s\",\"before_kb\":%d,\"peak_kb\":%d,\"after_kb\":%d,\"live_before\":%d,"
            + "\"live_after\":%d,\"documents\":%d}",
        name, status, note, before[1], peak, after[1], before[0], after[0], documents.size());
  }

  /** The documents in a file: all of it, or its lines that are not empty. */
  static List<byte[]> split(byte[] content, String lines) {
    if (!lines.equals("lines")) return List.of(content);
    List<byte[]> documents = new ArrayList<>();
    int start = 0;
    for (int i = 0; i <= content.length; i++) {
      if (i == content.length || content[i] == '\n') {
        if (i > start) documents.add(Arrays.copyOfRange(content, start, i));
        start = i + 1;
      }
    }
    return documents;
  }

  /** Whether the drivers know what they are asked for. A driver that does not must not answer. */
  static boolean known(String task, String documents, String schema) {
    boolean typed = task.equals("read-typed") || task.equals("write-typed");
    List<String> tasks = List.of("validate", "read", "read-use", "lookup", "write", "write-indented", "update");
    List<String> schemas = List.of("records", "record", "canada", "naturals", "floats", "strings", "map", "orders", "products", "events");
    return (typed || tasks.contains(task))
        && List.of("one", "lines").contains(documents)
        && (schemas.contains(schema) || (schema.equals("-") && !typed));
  }

  public static void main(String[] arguments) throws Throwable {
    if (arguments.length != 10) {
      System.err.println("expected 10 arguments, see drivers/README.md");
      System.exit(2);
    }
    String name = arguments[1], file = arguments[2], lines = arguments[3], schema = arguments[4], pointer = arguments[5];
    String samples = arguments[6], microseconds = arguments[7], target = arguments[9];
    boolean wantDigest = arguments[8].equals("1");
    if (samples.startsWith("threads:")) {
      System.out.printf("{\"task\":\"%s\",\"status\":\"unsupported\"}%n", name); // several threads are not measured for Java
      return;
    }
    if (samples.equals("memory")) {
      if (!known(name, lines, schema)) {
        System.out.printf("{\"task\":\"%s\",\"status\":\"unsupported\"}%n", name);
        return;
      }
      // The last argument names a small text of the same kind, so that the program itself is in memory.
      sink = measureMemory(name, split(Files.readAllBytes(Path.of(target)), lines), schema, pointer);
      System.out.println(measureMemory(name, split(Files.readAllBytes(Path.of(file)), lines), schema, pointer));
      return;
    }
    if (!known(name, lines, schema)) {
      System.err.printf("unknown: task %s, documents %s, schema %s%n", name, lines, schema);
      System.exit(64);
    }
    List<byte[]> documents = split(Files.readAllBytes(Path.of(file)), lines);
    Task task;
    try {
      task = makeTask(name, documents, schema, pointer);
    } catch (Throwable error) {
      if (!rejected(error)) throw error;
      // A writing task whose input the library does not read.
      System.out.printf("{\"task\":\"%s\",\"status\":\"rejected\",\"note\":\"input: %s\"}%n", name, describe(error));
      return;
    }
    if (task == null) {
      System.out.printf("{\"task\":\"%s\",\"status\":\"unsupported\"}%n", name);
      return;
    }
    // `xN`: every sample is a batch of N calls.
    long fixed = microseconds.startsWith("x") ? Long.parseLong(microseconds.substring(1)) : 0;
    double least = fixed > 0 ? 0 : Double.parseDouble(microseconds) * 1000;
    System.out.println(measure(name, task, Long.parseLong(samples), least, fixed, wantDigest, target, documents.size()));
  }
}
