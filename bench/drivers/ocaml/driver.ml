(* yojson: `Yojson.Safe` for the generic tasks, and for the typed ones types whose conversions ppx_deriving_yojson derives,
   which is how yojson is mostly used. They go through the tree: `of_yojson (Yojson.Safe.from_string text)`. The type
   with alternatives is converted by hand, as the derived form is `["View", {...}]`; so is the map, an object, which no
   derived conversion has. Integers are OCaml's `int` of 63 bits. See ../README.md for the protocol. *)

external now : unit -> (int[@untagged]) = "bench_now_byte" "bench_now" [@@noalloc]
external faults : unit -> (int[@untagged]) = "bench_faults_byte" "bench_faults" [@@noalloc]

type json = Yojson.Safe.t

(* The types of the typed tasks, as in ../cpp/schema.hpp. A field that is left out when it has no value has the default
   `None`: the derived reader then takes it as absent, and the writer leaves it out. The other optional fields are
   written as null, and must be there. *)

module Record = struct
  type t = { id : int; name : string; email : string option; active : bool; score : float; tags : string list }
  [@@deriving yojson { strict = false }]
end

module Records = struct
  type t = Record.t list [@@deriving yojson]
end

module Properties = struct
  type t = { name : string } [@@deriving yojson { strict = false }]
end

module Geometry = struct
  type t = { kind : string; [@key "type"] coordinates : (float * float) list list } [@@deriving yojson { strict = false }]
end

module Feature = struct
  type t = { kind : string; [@key "type"] properties : Properties.t; geometry : Geometry.t }
  [@@deriving yojson { strict = false }]
end

module Canada = struct
  type t = { kind : string; [@key "type"] features : Feature.t list } [@@deriving yojson { strict = false }]
end

(* Natural numbers: the derived reader of `int` would take negative ones too. *)
module Naturals = struct
  type t = int list

  let of_yojson : json -> (t, string) result = function
    | `List elements -> (
        try Ok (List.map (function `Int value when value >= 0 -> value | _ -> raise Exit) elements) with Exit -> Error "Naturals.t")
    | _ -> Error "Naturals.t"

  let to_yojson (values : t) : json = `List (List.map (fun value -> `Int value) values)
end

module Floats = struct
  type t = float list [@@deriving yojson]
end

module Strings = struct
  type t = string list [@@deriving yojson]
end

module Map = struct
  type t = (string * int) list

  let of_yojson : json -> (t, string) result = function
    | `Assoc members -> (
        try Ok (List.map (function name, `Int value when value >= 0 -> (name, value) | _ -> raise Exit) members)
        with Exit -> Error "Map.t")
    | _ -> Error "Map.t"

  let to_yojson (map : t) : json = `Assoc (List.map (fun (name, value) -> (name, `Int value)) map)
end

module Address = struct
  type t = {
    street : string;
    city : string;
    postcode : string;
    region : string option; [@default None]
    country : string;
  }
  [@@deriving yojson { strict = false }]
end

module Customer = struct
  type t = { id : int; name : string; email : string option; phone : string option; [@default None] address : Address.t }
  [@@deriving yojson { strict = false }]
end

module Item = struct
  type t = {
    sku : string;
    title : string;
    quantity : int;
    unit_price : float; [@key "unitPrice"]
    discount : float option; [@default None]
    note : string option;
  }
  [@@deriving yojson { strict = false }]
end

module Order = struct
  type t = {
    id : int;
    created_at : string; [@key "createdAt"]
    status : string;
    customer : Customer.t;
    shipping_address : Address.t option; [@key "shippingAddress"] [@default None]
    items : Item.t list;
    total : float;
    coupon : string option;
    gift : bool;
  }
  [@@deriving yojson { strict = false }]
end

module Orders = struct
  type t = Order.t list [@@deriving yojson]
end

module Product = struct
  type t = {
    id : int;
    sku : string;
    title : string;
    subtitle : string;
    description : string;
    brand : string;
    category : string;
    barcode : string;
    color : string;
    price : float;
    cost : float;
    tax_rate : float; [@key "taxRate"]
    weight : float;
    width : float;
    height : float;
    rating : float;
    review_count : int; [@key "reviewCount"]
    stock : int;
    reserved : int;
    supplier_id : int; [@key "supplierId"]
    active : bool;
    featured : bool;
    tags : string list;
    created_at : string; [@key "createdAt"]
    updated_at : string; [@key "updatedAt"]
  }
  [@@deriving yojson { strict = false }]
end

module Products = struct
  type t = Product.t list [@@deriving yojson]
end

module View = struct
  type t = { page : string; referrer : string option; seconds : float; offset : int } [@@deriving yojson { strict = false }]
end

module Login = struct
  type t = { method_ : string; [@key "method"] remember : bool } [@@deriving yojson { strict = false }]
end

module Purchase = struct
  type t = { order_id : int; [@key "orderId"] amount : float; skus : string list } [@@deriving yojson { strict = false }]
end

(* In JSON `"logout"`, `{"comment":"..."}`, and for the others an object with the name and an object of the fields. *)
module Action = struct
  type t = View of View.t | Login of Login.t | Logout | Purchase of Purchase.t | Comment of string

  let of_yojson : json -> (t, string) result = function
    | `String "logout" -> Ok Logout
    | `Assoc [ ("view", fields) ] -> Result.map (fun view -> View view) (View.of_yojson fields)
    | `Assoc [ ("login", fields) ] -> Result.map (fun login -> Login login) (Login.of_yojson fields)
    | `Assoc [ ("purchase", fields) ] -> Result.map (fun purchase -> Purchase purchase) (Purchase.of_yojson fields)
    | `Assoc [ ("comment", `String text) ] -> Ok (Comment text)
    | _ -> Error "Action.t"

  let to_yojson : t -> json = function
    | View view -> `Assoc [ ("view", View.to_yojson view) ]
    | Login login -> `Assoc [ ("login", Login.to_yojson login) ]
    | Logout -> `String "logout"
    | Purchase purchase -> `Assoc [ ("purchase", Purchase.to_yojson purchase) ]
    | Comment text -> `Assoc [ ("comment", `String text) ]
end

module Event = struct
  type t = { id : int; time : string; user : string; session : string; action : Action.t }
  [@@deriving yojson { strict = false }]
end

module Events = struct
  type t = Event.t list [@@deriving yojson]
end

(* The digest, see ../README.md: sums modulo 2^64, so in `Int64`. It is not timed. *)
module Sum = struct
  type t = { mutable shape : int64; mutable names : int64; mutable strings : int64; mutable numbers : int64 }

  let prime = 4294967291

  let create () = { shape = 0L; names = 0L; strings = 0L; numbers = 0L }

  let hash text =
    let h = ref 0 in
    String.iter (fun byte -> h := ((!h * 256) + Char.code byte) mod prime) text;
    Int64.of_int (!h + String.length text)

  let add sum weight = sum.shape <- Int64.add sum.shape (Int64.of_int weight)
  let null sum = add sum 1
  let boolean sum value = add sum (if value then 3 else 2)

  let number sum value =
    add sum 5;
    let bits = Int64.unsigned_rem (Int64.bits_of_float value) (Int64.of_int prime) in
    sum.numbers <- Int64.add sum.numbers (Int64.mul bits bits)

  let string sum text =
    add sum 7;
    sum.strings <- Int64.add sum.strings (hash text)

  let array sum = add sum 11
  let object_ sum = add sum 13
  let name sum text = sum.names <- Int64.add sum.names (hash text)
  let text sum = Printf.sprintf "%Lx:%Lx:%Lx:%Lx" sum.shape sum.names sum.strings sum.numbers

  let rec tree sum : json -> unit = function
    | `Null -> null sum
    | `Bool value -> boolean sum value
    | `Int value -> number sum (float_of_int value)
    | `Intlit digits -> number sum (float_of_string digits)
    | `Float value -> number sum value
    | `String text -> string sum text
    | `List elements ->
        array sum;
        List.iter (tree sum) elements
    | `Assoc members ->
        object_ sum;
        List.iter
          (fun (key, member) ->
            name sum key;
            tree sum member)
          members

  let record sum (r : Record.t) =
    object_ sum;
    number sum (float_of_int r.id);
    string sum r.name;
    (match r.email with Some email -> string sum email | None -> null sum);
    boolean sum r.active;
    number sum r.score;
    array sum;
    List.iter (string sum) r.tags

  let canada sum (c : Canada.t) =
    List.iter
      (fun (feature : Feature.t) ->
        List.iter
          (List.iter (fun (x, y) ->
               number sum x;
               number sum y))
          feature.geometry.coordinates)
      c.features

  let list each sum values =
    array sum;
    List.iter (each sum) values

  let map sum (values : Map.t) =
    object_ sum;
    List.iter
      (fun (key, value) ->
        name sum key;
        number sum (float_of_int value))
      values

  let rec without_null : json -> json = function
    | `List elements -> `List (List.map without_null elements)
    | `Assoc members -> `Assoc (List.filter_map (fun (key, member) -> if member = `Null then None else Some (key, without_null member)) members)
    | other -> other

  (* For the types with optional fields and alternatives, that of the text, names included, without null: a value does not
     say whether a field was absent or null. *)
  let as_text to_yojson sum value = tree sum (without_null (to_yojson value))
end

(* What `read-use` does with every value: as little as possible, but enough that it must be there. *)
module Use = struct
  type t = { mutable values : int; mutable names : int; mutable strings : int; mutable numbers : int }

  let create () = { values = 0; names = 0; strings = 0; numbers = 0 }

  let touch text =
    let length = String.length text in
    if length = 0 then 0 else length + Char.code (String.unsafe_get text (length - 1))

  let rec tree sum : json -> unit = function
    | `Null -> sum.values <- sum.values + 1
    | `Bool value -> sum.values <- sum.values + 1; sum.numbers <- sum.numbers + Bool.to_int value
    | `Int value -> sum.values <- sum.values + 1; sum.numbers <- sum.numbers + value
    | `Intlit digits ->
        (* yojson keeps an integer beyond 63 bits as text; it is converted, as by a program that computes with it *)
        sum.values <- sum.values + 1;
        sum.numbers <- sum.numbers + Int64.to_int (Int64.bits_of_float (float_of_string digits))
    | `Float value -> sum.values <- sum.values + 1; sum.numbers <- sum.numbers + Int64.to_int (Int64.bits_of_float value)
    | `String text -> sum.values <- sum.values + 1; sum.strings <- sum.strings + touch text
    | `List elements ->
        sum.values <- sum.values + 1;
        List.iter (tree sum) elements
    | `Assoc members ->
        sum.values <- sum.values + 1;
        List.iter
          (fun (key, member) ->
            sum.names <- sum.names + touch key;
            tree sum member)
          members

  (* Without the sum of the numbers, whose meaning depends on the type of number of the library. *)
  let text sum = Printf.sprintf "%x:%x:%x:0" sum.values sum.names sum.strings
end

type task = {
  call : unit -> int;  (** one call on every document; the size of the output *)
  digest : (unit -> string) option;
  output : (int -> string) option;  (** the text written for one document *)
  hold : unit -> Obj.t;  (** one call whose result is kept *)
}

let parse text = Yojson.Safe.from_string text

(* A task that makes a value from each document. *)
let reading documents read digest =
  {
    call =
      (fun () ->
        Array.iter (fun document -> ignore (Sys.opaque_identity (read document))) documents;
        0);
    digest =
      Option.map
        (fun add () ->
          let sum = Sum.create () in
          Array.iter (fun document -> add sum (read document)) documents;
          Sum.text sum)
        digest;
    output = None;
    hold = (fun () -> Obj.repr (Array.map read documents));
  }

(* A task that writes a text for each of `count` documents. *)
let writing count write =
  {
    call =
      (fun () ->
        let size = ref 0 in
        for i = 0 to count - 1 do
          size := !size + String.length (Sys.opaque_identity (write i))
        done;
        !size);
    digest = None;
    output = Some write;
    hold = (fun () -> Obj.repr (Array.init count write));
  }

(* The place that a JSON Pointer names. *)
let rec find (tree : json) path =
  match (path, tree) with
  | [], _ -> tree
  | key :: rest, `Assoc members -> find (List.assoc key members) rest
  | key :: rest, `List elements -> find (List.nth elements (int_of_string key)) rest
  | _ -> raise Not_found

(* The tree is immutable: what lies on the way to the place is built again. The place must be there: a value is replaced,
   and none is added. *)
let rec replace (tree : json) path (value : json) : json =
  match (path, tree) with
  | [], _ -> value
  | key :: _, `Assoc members when not (List.mem_assoc key members) -> raise Not_found
  | key :: _, `List elements when (match int_of_string_opt key with Some i -> i < 0 || i >= List.length elements | None -> true) -> raise Not_found
  | key :: rest, `Assoc members -> `Assoc (List.map (fun (name, member) -> if name = key then (name, replace member rest value) else (name, member)) members)
  | key :: rest, `List elements ->
      let i = int_of_string key in
      `List (List.mapi (fun j element -> if j = i then replace element rest value else element) elements)
  | _ -> raise Not_found

(* Check the text without building anything: the lexer passes over the value. *)
let validate text =
  let lexbuf = Lexing.from_string text in
  let state = Yojson.Safe.init_lexer () in
  Yojson.Safe.read_space state lexbuf;
  Yojson.Safe.skip_json state lexbuf;
  Yojson.Safe.read_space state lexbuf;
  if not (Yojson.Safe.read_eof lexbuf) then failwith "text after the value"

let typed task documents of_yojson to_yojson digest =
  let read text = match of_yojson (parse text) with Ok value -> value | Error path -> failwith path in
  if task = "read-typed" then reading documents read (Some digest)
  else
    let values = Array.map read documents in
    writing (Array.length documents) (fun i -> Yojson.Safe.to_string (to_yojson values.(i)))

let use_all documents =
  let sum = Use.create () in
  Array.iter (fun document -> Use.tree sum (parse document)) documents;
  sum

(* The task, or `None` if the library does not have it. Raises if a writing task cannot read its input. *)
let make_task task documents schema pointer =
  let count = Array.length documents in
  let path = match String.split_on_char '/' pointer with _ :: path -> path | [] -> [] in
  match (task, schema) with
  | "validate", _ -> Some { (reading documents validate None) with hold = (fun () -> Obj.repr (Array.iter validate documents)) }
  | "read", _ -> Some (reading documents parse (Some Sum.tree))
  | "read-use", _ ->
      Some
        {
          call =
            (fun () ->
              ignore (Sys.opaque_identity (use_all documents));
              0);
          digest = Some (fun () -> Use.text (use_all documents));
          output = None;
          hold =
            (fun () ->
              let trees = Array.map parse documents in
              let sum = Use.create () in
              Array.iter (Use.tree sum) trees;
              ignore (Sys.opaque_identity sum);
              Obj.repr trees);
        }
  | "lookup", _ ->
      let lookup document = match find (parse document) path with `String text -> text | _ -> raise Not_found in
      Some (reading documents lookup (Some Sum.string))
  | "update", _ -> Some (writing count (fun i -> Yojson.Safe.to_string (replace (parse documents.(i)) path (`String "changed"))))
  | ("write" | "write-indented"), _ ->
      let trees = Array.map parse documents in
      let write = if task = "write" then fun tree -> Yojson.Safe.to_string tree else fun tree -> Yojson.Safe.pretty_to_string tree in
      Some (writing count (fun i -> write trees.(i)))
  | ("read-typed" | "write-typed"), "records" -> Some (typed task documents Records.of_yojson Records.to_yojson (Sum.list Sum.record))
  | ("read-typed" | "write-typed"), "record" -> Some (typed task documents Record.of_yojson Record.to_yojson Sum.record)
  | ("read-typed" | "write-typed"), "canada" -> Some (typed task documents Canada.of_yojson Canada.to_yojson Sum.canada)
  | ("read-typed" | "write-typed"), "naturals" ->
      Some (typed task documents Naturals.of_yojson Naturals.to_yojson (Sum.list (fun sum n -> Sum.number sum (float_of_int n))))
  | ("read-typed" | "write-typed"), "floats" -> Some (typed task documents Floats.of_yojson Floats.to_yojson (Sum.list Sum.number))
  | ("read-typed" | "write-typed"), "strings" -> Some (typed task documents Strings.of_yojson Strings.to_yojson (Sum.list Sum.string))
  | ("read-typed" | "write-typed"), "map" -> Some (typed task documents Map.of_yojson Map.to_yojson Sum.map)
  | ("read-typed" | "write-typed"), "orders" -> Some (typed task documents Orders.of_yojson Orders.to_yojson (Sum.as_text Orders.to_yojson))
  | ("read-typed" | "write-typed"), "products" ->
      Some (typed task documents Products.of_yojson Products.to_yojson (Sum.as_text Products.to_yojson))
  | ("read-typed" | "write-typed"), "events" -> Some (typed task documents Events.of_yojson Events.to_yojson (Sum.as_text Events.to_yojson))
  | _ -> None

(* A field of /proc/self/status, in kB. *)
let memory field =
  In_channel.with_open_text "/proc/self/status" (fun status ->
      let rec look () =
        match In_channel.input_line status with
        | None -> 0
        | Some line when String.starts_with ~prefix:field line ->
            Scanf.sscanf (String.sub line (String.length field) (String.length line - String.length field)) " %d" Fun.id
        | Some _ -> look ()
      in
      look ())

(* Start the peak of the resident memory afresh. *)
let clear_refs () = try Out_channel.with_open_text "/proc/self/clear_refs" (fun out -> output_string out "5") with Sys_error _ -> ()

let clean note =
  String.map (fun c -> if c = '"' || c = '\\' || c < ' ' || c > '~' then ' ' else c) (if String.length note > 150 then String.sub note 0 150 else note)

(* A rejection: anything that the library raises, but not the lack of memory. *)
let rejected = function Out_of_memory -> false | _ -> true

(* The duration of `calls` calls, in nanoseconds. A rejection is timed like a success. *)
let time call calls =
  let start = now () in
  for _ = 1 to calls do
    try ignore (Sys.opaque_identity (call ())) with error when rejected error -> ()
  done;
  float_of_int (now () - start)

let measure name task samples least fixed want_digest target count =
  clear_refs ();
  let before = memory "VmRSS:" in
  let start = now () in
  let status, note, written =
    match task.call () with size -> ("ok", "", size) | exception error when rejected error -> ("rejected", Printexc.to_string error, 0)
  in
  let first = float_of_int (now () - start) in
  let peak = memory "VmHWM:" in
  let samples = if fixed > 0 then samples else if first > 10e9 then 0 else if first > 2e9 then min samples 3 else samples in
  let batch = ref (if fixed > 0 then fixed else 1) in
  if samples > 0 && least > 0. && first < least then begin
    (* The first call is slow, so the size of a batch is set from later ones. *)
    let each = ref first in
    try
      for _ = 1 to 6 do
        batch := int_of_float (least /. Float.max !each 1.) + 1;
        let total = time task.call !batch in
        each := total /. float_of_int !batch;
        if total >= least *. 0.8 then raise Exit
      done
    with Exit -> ()
  end;
  let faults_before = faults () in
  let times = List.init samples (fun _ -> time task.call !batch /. float_of_int !batch) in
  let per_call = if samples > 0 then float_of_int (faults () - faults_before) /. float_of_int (samples * !batch) else 0. in
  let digest = match task.digest with Some digest when status = "ok" && want_digest -> digest () | _ -> "" in
  (match task.output with
  | Some output when status = "ok" && target <> "-" ->
      Out_channel.with_open_bin target (fun out ->
          for i = 0 to count - 1 do
            output_string out (output i);
            output_char out '\n'
          done)
  | _ -> ());
  Printf.printf
    {|{"task":"%s","status":"%s","note":"%s","batch":%d,"first_ns":%.0f,"samples_ns":[%s],"faults":%.1f,"out_bytes":%d,"rss_before_kb":%d,"rss_peak_kb":%d,"digest":"%s"}|}
    name status (clean note) !batch first
    (String.concat "," (List.map (Printf.sprintf "%.1f") times))
    per_call written before peak digest;
  print_newline ()

(* Give free memory back; the bytes in use, as the collector counts them, and the memory that the process has. *)
let settle () =
  Gc.compact ();
  let live = (Gc.stat ()).live_words * (Sys.word_size / 8) in
  (live, memory "VmRSS:")

(* The memory that one operation needs, and that its result keeps. *)
let measure_memory name documents schema pointer =
  match make_task name documents schema pointer with
  | None -> Printf.sprintf {|{"task":"%s","status":"unsupported"}|} name
  | exception error when rejected error -> Printf.sprintf {|{"task":"%s","status":"rejected","note":"input: %s"}|} name (clean (Printexc.to_string error))
  | Some task ->
      let live_before, before = settle () in
      clear_refs ();
      let result = try Ok (task.hold ()) with error when rejected error -> Error (Printexc.to_string error) in
      let peak = memory "VmHWM:" in
      let live_after, after = settle () in
      let status, note = match result with Ok _ -> ("ok", "") | Error note -> ("rejected", clean note) in
      ignore (Sys.opaque_identity result);
      Printf.sprintf
        {|{"task":"%s","status":"%s","note":"%s","before_kb":%d,"peak_kb":%d,"after_kb":%d,"live_before":%d,"live_after":%d,"documents":%d}|}
        name status note before peak after live_before live_after (Array.length documents)

let split content lines =
  if lines = "lines" then Array.of_list (List.filter (fun line -> line <> "") (String.split_on_char '\n' content)) else [| content |]

(* Whether the drivers know what they are asked for. A driver that does not must not answer. *)
let known task documents schema =
  let typed = task = "read-typed" || task = "write-typed" in
  (typed || List.mem task [ "validate"; "read"; "read-use"; "lookup"; "write"; "write-indented"; "update" ])
  && List.mem documents [ "one"; "lines" ]
  && (List.mem schema [ "records"; "record"; "canada"; "naturals"; "floats"; "strings"; "map"; "orders"; "products"; "events" ]
     || (schema = "-" && not typed))

let read_file file = In_channel.with_open_bin file In_channel.input_all

let () =
  match Sys.argv with
  | [| _; _library; name; file; lines; schema; pointer; samples; microseconds; digest; target |] ->
      if String.starts_with ~prefix:"threads:" samples then
        (* Several threads are not measured for this library. *)
        print_endline (Printf.sprintf {|{"task":"%s","status":"unsupported"}|} name)
      else if samples = "memory" then
        if not (known name lines schema) then print_endline (Printf.sprintf {|{"task":"%s","status":"unsupported"}|} name)
        else begin
          (* The last argument names a small text of the same kind, so that the program itself is in memory. *)
          let small = split (read_file target) lines and documents = split (read_file file) lines in
          ignore (Sys.opaque_identity (measure_memory name small schema pointer));
          print_endline (measure_memory name documents schema pointer)
        end
      else if not (known name lines schema) then begin
        prerr_endline (Printf.sprintf "unknown: task %s, documents %s, schema %s" name lines schema);
        exit 64
      end
      else begin
        let documents = split (read_file file) lines in
        match make_task name documents schema pointer with
        | None -> print_endline (Printf.sprintf {|{"task":"%s","status":"unsupported"}|} name)
        | exception error when rejected error ->
            (* A writing task whose input the library does not read. *)
            print_endline (Printf.sprintf {|{"task":"%s","status":"rejected","note":"input: %s"}|} name (clean (Printexc.to_string error)))
        | Some task ->
            (* `xN`: every sample is a batch of N calls. *)
            let fixed, least =
              if String.starts_with ~prefix:"x" microseconds then (int_of_string (String.sub microseconds 1 (String.length microseconds - 1)), 0.)
              else (0, float_of_string microseconds *. 1000.)
            in
            measure name task (int_of_string samples) least fixed (digest = "1") target (Array.length documents)
      end
  | _ ->
      prerr_endline "expected 10 arguments, see drivers/README.md";
      exit 2
