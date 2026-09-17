/-
Well-founded recursion through `Std.TreeMap.Raw`.

`Lean.Json` is a nested inductive type whose objects are `Std.TreeMap.Raw String Json`. To
define `render` by well-founded recursion on `sizeOf` with its body unchanged, the recursive
call inside `kvs.foldl (fun acc k j => … render j …)` must come with the information that `j`
is stored in `kvs`. The lemma `foldl_wfParam` below, registered with `wf_preprocess`, rewrites
such a fold into a fold over `kvs.toList.attach`, exactly as the toolchain's
`List.foldl_wfParam` does for lists; and `sizeOf_lt_of_mem_toList` bounds the size of a stored
value by the size of the map.
-/
import Std.Data.TreeMap.Raw
import Std.Data.TreeMap.Raw.Lemmas

namespace Std.DTreeMap.Internal.Impl

variable {α : Type u} {β : α → Type v} [SizeOf α] [∀ a, SizeOf (β a)]

theorem sizeOf_lt_of_mem_toListModel {t : Impl α β} {p : (a : α) × β a}
    (h : p ∈ t.toListModel) : sizeOf p.2 < sizeOf t := by
  induction t with
  | leaf => simp [toListModel] at h
  | inner sz k v l r ihl ihr =>
    simp only [toListModel, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · have := ihl h
      simp only [Impl.inner.sizeOf_spec]
      omega
    · subst h
      simp only [Impl.inner.sizeOf_spec]
      omega
    · have := ihr h
      simp only [Impl.inner.sizeOf_spec]
      omega

end Std.DTreeMap.Internal.Impl

namespace Std.TreeMap.Raw

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [SizeOf α] [SizeOf β]

theorem sizeOf_lt_of_mem_toList {t : Raw α β cmp} {p : α × β} (h : p ∈ t.toList) :
    sizeOf p.2 < sizeOf t := by
  rcases t with ⟨⟨t⟩⟩
  simp only [toList, DTreeMap.Raw.Const.toList,
    DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  have := DTreeMap.Internal.Impl.sizeOf_lt_of_mem_toListModel hq
  simp only [Raw.mk.sizeOf_spec, DTreeMap.Raw.mk.sizeOf_spec]
  omega

omit [SizeOf α] [SizeOf β] in
@[wf_preprocess]
theorem foldl_wfParam {δ : Type w} {t : Raw α β cmp} {f : δ → α → β → δ} {init : δ} :
    (wfParam t).foldl f init =
      t.toList.attach.unattach.foldl (fun acc p => f acc p.1 p.2) init := by
  simp [wfParam, foldl_eq_foldl_toList]

omit [SizeOf α] [SizeOf β] in
/-- A recursion through `t.toList` (for instance `t.toList.map f`) is given, by the toolchain's
`List.map_unattach` and its relatives, the information that each element is a member of
`t.toList`, so that `sizeOf_lt_of_mem_toList` applies. -/
@[wf_preprocess]
theorem toList_wfParam {t : Raw α β cmp} : (wfParam t).toList = t.toList.attach.unattach := by
  simp [wfParam]

end Std.TreeMap.Raw
