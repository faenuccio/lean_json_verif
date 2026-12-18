"""Generate quick text readers (no proofs) for the bench types. Output: Lean code for namespace Q."""
import sys

S = "str"; N = "nat"; I = "int"; F = "float"; B = "bool"
def opt(s): return ("opt", s)
def arr(s): return ("arr", s)
def pair(a, b): return ("pair", a, b)
def st(t): return ("st", t)

# name -> (fields: (lean, json, scanner, type), build or None)
T = {}
T["Record"] = [("id", "id", N, "Nat"), ("name", "name", S, "String"), ("email", "email", opt(S), "Option String"),
               ("active", "active", B, "Bool"), ("score", "score", F, "Float"), ("tags", "tags", arr(S), "Array String")]
T["Properties"] = [("name", "name", S, "String")]
T["Geometry"] = [("type", "type", S, "String"), ("coordinates", "coordinates", arr(arr(pair(F, F))), "Array (Array (Float × Float))")]
T["Feature"] = [("type", "type", S, "String"), ("properties", "properties", st("Properties"), "Properties"),
                ("geometry", "geometry", st("Geometry"), "Geometry")]
T["Canada"] = [("type", "type", S, "String"), ("features", "features", arr(st("Feature")), "Array Feature")]
T["Address"] = [("street", "street", S, "String"), ("city", "city", S, "String"), ("postcode", "postcode", S, "String"),
                ("region?", "region", opt(S), "Option String"), ("country", "country", S, "String")]
T["Customer"] = [("id", "id", N, "Nat"), ("name", "name", S, "String"), ("email", "email", opt(S), "Option String"),
                 ("phone?", "phone", opt(S), "Option String"), ("address", "address", st("Address"), "Address")]
T["Item"] = [("sku", "sku", S, "String"), ("title", "title", S, "String"), ("quantity", "quantity", N, "Nat"),
             ("unitPrice", "unitPrice", F, "Float"), ("discount?", "discount", opt(F), "Option Float"), ("note", "note", opt(S), "Option String")]
T["Order"] = [("id", "id", N, "Nat"), ("createdAt", "createdAt", S, "String"), ("status", "status", S, "String"),
              ("customer", "customer", st("Customer"), "Customer"), ("shippingAddress?", "shippingAddress", opt(st("Address")), "Option Address"),
              ("items", "items", arr(st("Item")), "Array Item"), ("total", "total", F, "Float"), ("coupon", "coupon", opt(S), "Option String"),
              ("gift", "gift", B, "Bool")]
T["Product"] = [("id", "id", N, "Nat")] + [(n, n, S, "String") for n in "sku title subtitle description brand category barcode color".split()] + \
    [(n, n, F, "Float") for n in "price cost taxRate weight width height rating".split()] + \
    [("reviewCount", "reviewCount", N, "Nat"), ("stock", "stock", I, "Int"), ("reserved", "reserved", N, "Nat"),
     ("supplierId", "supplierId", N, "Nat"), ("active", "active", B, "Bool"), ("featured", "featured", B, "Bool"),
     ("tags", "tags", arr(S), "Array String"), ("createdAt", "createdAt", S, "String"), ("updatedAt", "updatedAt", S, "String")]
T["Event"] = [("id", "id", N, "Nat"), ("time", "time", S, "String"), ("user", "user", S, "String"), ("session", "session", S, "String"),
              ("action", "action", ("raw", "action"), "Action")]
# argument objects of Action
ARGS = {}
ARGS["View"] = ([("page", "page", S, "String"), ("referrer", "referrer", opt(S), "Option String"), ("seconds", "seconds", F, "Float"),
                 ("offset", "offset", I, "Int")], "Action.view r.page r.referrer r.seconds r.offset")
ARGS["Login"] = ([("method", "method", S, "String"), ("remember", "remember", B, "Bool")], "Action.login r.method r.remember")
ARGS["Purchase"] = ([("orderId", "orderId", N, "Nat"), ("amount", "amount", F, "Float"), ("skus", "skus", arr(S), "Array String")],
                    "Action.purchase r.orderId r.amount r.skus")
WIDE_TYPES = [(N, "Nat"), (S, "String"), (F, "Float"), (B, "Bool"), (opt(S), "Option String")]
T["Wide"] = [(f"f{k}", f"f{k}", WIDE_TYPES[k % 5][0], WIDE_TYPES[k % 5][1]) for k in range(100)]


def sc(s):
    if isinstance(s, str):
        return s
    if s[0] == "opt": return f"(opt {sc(s[1])})"
    if s[0] == "arr": return f"(arr {sc(s[1])})"
    if s[0] == "pair": return f"(pair {sc(s[1])} {sc(s[2])})"
    if s[0] == "st": return f"{s[1]}_scan"
    if s[0] == "raw": return f"{s[1]}_scan"


def fname(lean):
    return lean.replace("?", "Q")


def struct(name, fields, build):
    n = len(fields)
    masks = (n + 63) // 64
    out = [f"structure {name}_Acc where"]
    for m in range(masks):
        out.append(f"  seen{m} : UInt64 := 0")
    for lean, _, _, ty in fields:
        out.append(f"  {fname(lean)} : {ty} := default")
    out.append("  deriving Inhabited")
    out.append("")
    names = ", ".join(f'"{j}"' for _, j, _, _ in fields)
    out.append(f"def {name}_names : Array String := #[{names}]")
    out.append("")
    out.append(f"mutual")
    return out


def body(name, fields, build):
    n = len(fields)
    masks = (n + 63) // 64
    out = []
    if n > 0:
        for k, (lean, _, s, ty) in enumerate(fields):
            m, bit = k // 64, 1 << (k % 64)
            out.append(f"@[noinline] def {name}_set{k} (r : {name}_Acc) (x : {ty}) : {name}_Acc := {{ r with {fname(lean)} := x, seen{m} := r.seen{m} ||| {bit} }}")
    out.append(f"mutual")
    out.append(f"@[noinline] partial def {name}_next (a : ByteArray) (r : {name}_Acc) (e : USize) (p : Nat) : R {name}_Acc :=")
    out.append("  let m := skipWs a e")
    out.append("  let c := byteAt a m")
    out.append(f"  if c = 0x2C then {name}_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail")
    out.append("")
    out.append(f"partial def {name}_mem (a : ByteArray) (i : USize) (r : {name}_Acc) (hint : Nat) : R {name}_Acc :=")
    out.append("  let j := skipWs a i")
    out.append("  if byteAt a j ≠ 0x22 then fail else")
    out.append("  let v := stringEnd a (j + 1) false")
    out.append("  if v = 0 then fail else")
    out.append("  let k := tok a (v / 2).toUSize 0x3A")
    out.append("  if k = 0 then fail else")
    out.append(f"    let p := placeOf a j v {name}_names hint")
    out.append(f"    let next (r : {name}_Acc) (e : USize) : R {name}_Acc := {name}_next a r e p")
    for k, (lean, _, s, _) in enumerate(fields):
        m, bit = k // 64, 1 << (k % 64)
        kw = "if" if k == 0 else "else if"
        upd = f"{{ r with {fname(lean)} := x, seen{m} := r.seen{m} ||| {bit} }}" if n <= 0 else f"{name}_set{k} r x"
        out.append(f"    {kw} p = {k} then if r.seen{m} &&& {bit} ≠ 0 then fail else let y := {sc(s)} a k; "
                   f"if y.stop = 0 then fail else let x := y.val; next ({upd}) y.stop")
    out.append("    else let e := skip a k; if e = 0 then fail else next r e")
    out.append("end")
    out.append("")
    # required masks
    req = [0] * masks
    for k, (_, _, s, _) in enumerate(fields):
        if not (isinstance(s, tuple) and s[0] == "opt"):
            req[k // 64] |= 1 << (k % 64)
    cond = " && ".join(f"r.seen{m} &&& {req[m]} = {req[m]}" for m in range(masks))
    if build is None:
        build = "{ " + ", ".join(f"{lean} := r.{fname(lean)}" for lean, _, _, _ in fields) + " }"
        ty = name
    else:
        ty = "Action"
    out.append(f"partial def {name}_scan (a : ByteArray) (i : USize) : R {ty} :=")
    out.append("  let j := tok a i 0x7B")
    out.append("  if j = 0 then fail else")
    out.append(f"  let res : R {name}_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{{}}, e⟩ else {name}_mem a j {{}} 0")
    out.append("  if res.stop = 0 then fail else")
    out.append("  let r := res.val")
    out.append(f"  if {cond} then ⟨{build}, res.stop⟩ else fail")
    out.append("")
    return out


order = ["Record", "Properties", "Geometry", "Feature", "Canada", "Address", "Customer", "Item", "Order", "Product", "View", "Login",
         "Purchase", "Event", "Wide"]
lines = []
for name in order:
    if name in ARGS:
        fields, build = ARGS[name]
    else:
        fields, build = T[name], None
    lines += struct(name, fields, build)[:-1]
    if name == "Event":
        lines += ACTION if False else []
    lines += body(name, fields, build)
    if name == "Purchase":
        lines += """partial def action_scan (a : ByteArray) (i : USize) : R Action :=
  let j := skipWs a i
  if byteAt a j = 0x22 then
    let r := str a j
    if r.stop ≠ 0 ∧ r.val == "logout" then ⟨.logout, r.stop⟩ else fail
  else
  let j := tok a j 0x7B
  if j = 0 then fail else
  let r := str a j
  if r.stop = 0 then fail else
  let k := tok a r.stop 0x3A
  if k = 0 then fail else
  let s := r.val
  let x : R Action :=
    if s == "view" then View_scan a k else if s == "login" then Login_scan a k
    else if s == "purchase" then Purchase_scan a k
    else if s == "comment" then let c := str a k; if c.stop = 0 then fail else ⟨.comment c.val, c.stop⟩
    else fail
  if x.stop = 0 then fail else
  let e := tok a x.stop 0x7D
  if e = 0 then fail else ⟨x.val, e⟩
""".splitlines() + [""]
print("\n".join(lines))
