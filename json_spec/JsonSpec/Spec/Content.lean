/-
# What a JSON text says

A JSON text is "a serialized value" (RFC 8259 §2; RFC stands for Request for Comments): null, a
Boolean, a number, a string, an array or an object. The type `Content` represents what the text says:

* a number is the exact number (`JsonSpec.Decimal`);
* a string is the sequence of its UTF-16 code units (`JsonSpec.Spec.Utf16`), a lone surrogate included,
  although it "cannot encode Unicode characters" (§8.2);
* an object is the list of *all* its members in the order of the text, also when several have the
  same name.

**What is dropped, and what is kept.** The spelling is dropped deliberately: `1.0` and `1` are one number,
`"/"` and `"\/"` one string, and whitespace says nothing. The order of the members is kept, although "An
object is an unordered collection" (§1): the RFC notes that some software makes it visible (§4), and
which member is the first or the last with its name depends on it. It is disregarded where values are
compared (`Value.Equiv`).

The grammar (`JsonSpec.Spec.Grammar`) assigns to every JSON text exactly one content. What software makes
of a content in which a surrogate stands alone or a name is repeated is another matter, on which the
RFC observes that software differs. It is the subject of `JsonSpec.Policy`.

**What has to be read.** The type `Content`. The rest of the file is an induction principle.
-/
module

public import JsonSpec.Spec.Decimal

@[expose] public section

namespace JsonSpec

/-- What a JSON text says: see the file header. -/
inductive Content where
  | null
  | bool (b : Bool)
  | number (d : Decimal)
  /-- A string, by its UTF-16 code units. -/
  | string (units : List UInt16)
  | array (elems : List Content)
  /-- An object: every member of the text, in its order, each a name and a content. -/
  | object (members : List (List UInt16 × Content))
  deriving Inhabited

namespace Content

/-- Induction on contents, with hypotheses for every element of an array and every member of an
object. -/
theorem inductionOn {motive : Content → Prop} (c : Content)
    (null : motive .null)
    (bool : ∀ b, motive (.bool b))
    (number : ∀ d, motive (.number d))
    (string : ∀ us, motive (.string us))
    (array : ∀ cs, (∀ e ∈ cs, motive e) → motive (.array cs))
    (object : ∀ ms, (∀ p ∈ ms, motive p.2) → motive (.object ms)) : motive c :=
  Content.rec (motive_1 := motive) (motive_2 := fun cs => ∀ e ∈ cs, motive e)
    (motive_3 := fun ms => ∀ p ∈ ms, motive p.2) (motive_4 := fun p => motive p.2)
    null bool number string array object
    (fun _ h => nomatch h) (fun _ _ h ih => List.forall_mem_cons.mpr ⟨h, ih⟩)
    (fun _ h => nomatch h) (fun _ _ h ih => List.forall_mem_cons.mpr ⟨h, ih⟩)
    (fun _ _ h => h) c

end Content

end JsonSpec
