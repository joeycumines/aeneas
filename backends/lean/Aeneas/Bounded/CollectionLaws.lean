module
public import Aeneas.Bounded.Collections

/-!
# Laws for live elements

Rust references below are relative to `library/` at rustc
`739adecd444342128b4ef32cbbd8352856cb1651` (nightly-2026-11-25,
`aarch64-apple-darwin`). The laws characterize the Lean primitives. Their
Rust correspondence uses the live-element view: for a shared reference
observe the referenced value, and for an iterator observe the unvisited
suffix. Capacity, addresses, allocator behavior and unwinding are outside
that view.

* `core/src/slice/mod.rs:118,1061`, `core/src/slice/index.rs:18,236` and
  `core/src/panicking.rs:268`: length is slice metadata; `usize` indexing
  checks against that length and panics when out of bounds. `next` returns
  the old head, advancing the pointer for non-ZSTs or decreasing the count
  for ZSTs. At the end it returns `None` without advancing
  (`core/src/slice/iter.rs:19,33`, `core/src/slice/iter/macros.rs:157–191`).
* `alloc/src/vec/mod.rs:1809,4182` and `core/src/slice/index.rs:31,243`:
  `IndexMut` delegates to the mutable slice over the initialized elements.
  For `usize` the intrinsic checks the same bound as `Index`. The exclusive
  borrow gives the caller one element, not the vector or its length; ending
  the loan restores exactly that slot, with no allocation or element clone.
  The live-element law does not model a user-defined destructor on assignment.
* `alloc/src/vec/mod.rs:473,997,1773,3165,3190,4091,4173`: `new` has length
  zero, dereference borrows precisely the initialized prefix, and successful
  push writes at the old length before increasing it. The arithmetic bound
  in this module checks only the live count. For a non-ZST, a caller must
  justify the byte layout of the actual capacity, including the growth
  chosen by `alloc/src/raw_vec/mod.rs:524–554`, and successful allocation
  when needed. `core/src/mem/mod.rs:1658` distinguishes the byte limit on
  non-ZST slices from `usize::MAX` for ZSTs. ZST vector capacity is also
  `usize::MAX` (`alloc/src/raw_vec/mod.rs:640`); exceeding it is capacity
  overflow (`:533–537,926–930`), with no backing element bytes. The model's
  size error does not describe non-ZST allocation failures or their ordering.
* `core/src/option.rs:633,682,743,2278`: the tests observe only the variant,
  `as_ref` borrows its payload if present, and `clone` calls the payload
  clone only for `Some`.
* `alloc/src/vec/mod.rs:3729,4116,4361–4389`, `alloc/src/vec/spec_extend.rs`
  lines 22–28 and 41–60, and `alloc/src/slice.rs:372–460`: in the general clone path,
  `to_vec` initializes in source order, `Vec::clone` delegates to it after
  cloning the allocator, and `extend_from_slice` reserves and appends in
  source order (`core/src/iter/adapters/cloned.rs:41–65,143`,
  `core/src/slice/iter/macros.rs:268–282`). Allocator cloning and reserve
  must succeed before element-clone behavior can be compared. The
  `TrivialClone` paths copy in bulk and rely on identity, effect-free
  element clones (`core/src/clone.rs:253–283`).
  Unwinding an element panic can leave a cloned prefix in an extended
  vector (`alloc/src/vec/set_len_on_drop.rs:28`). The error result carries
  no post-panic vector or destruction effects. Exhaustion is internal to
  the Lean model and has no Rust outcome.
-/

public section
namespace Aeneas.Bounded

namespace Slice

theorem val_inj {s t : Slice α} (h : s.val = t.val) : s = t := by
  cases s
  cases t
  cases h
  congr 1
  apply Subsingleton.elim

theorem eq_iff_val_eq {s t : Slice α} : s = t ↔ s.val = t.val :=
  ⟨congrArg Slice.val, val_inj⟩

theorem index_usize_eq_ok_iff {s : Slice α} {i : Std.Usize} {x : α} :
    s.index_usize i = .ok x ↔ ∃ h : i.val < s.val.length, s.val[i.val] = x := by
  by_cases h : i.val < s.val.length <;> simp [index_usize, h]

theorem index_usize_of_lt (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    s.index_usize i = .ok s.val[i.val] := index_usize_eq_ok_iff.mpr ⟨h, rfl⟩

theorem index_usize_eq_fail_iff {s : Slice α} {i : Std.Usize} {e : Error} :
    s.index_usize i = .fail e ↔ s.val.length ≤ i.val ∧ e = .arrayOutOfBounds := by
  by_cases h : i.val < s.val.length <;> simp [index_usize, h, ← Nat.not_lt, eq_comm]

theorem index_usize_ne_exhausted (s : Slice α) (i : Std.Usize) :
    s.index_usize i ≠ .exhausted := by
  by_cases h : i.val < s.val.length <;> simp [index_usize, h]

theorem index_mut_usize_of_lt (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    s.index_mut_usize i = .ok (s.val[i.val], s.set i) := by
  rw [index_mut_usize, lookup_eq, index_usize_of_lt s i h]
  rfl

theorem index_mut_usize_eq_ok_iff {s : Slice α} {i : Std.Usize} {x : α} {back} :
    s.index_mut_usize i = .ok (x, back) ↔
      ∃ h : i.val < s.val.length, s.val[i.val] = x ∧ back = s.set i := by
  by_cases h : i.val < s.val.length
  · simp [index_mut_usize_of_lt s i h, h, eq_comm]
  · simp [index_mut_usize, lookup_eq, index_usize, h]

theorem index_mut_usize_eq_fail_iff {s : Slice α} {i : Std.Usize} {e : Error} :
    s.index_mut_usize i = .fail e ↔ s.val.length ≤ i.val ∧ e = .arrayOutOfBounds := by
  by_cases h : i.val < s.val.length <;>
    simp [index_mut_usize, lookup_eq, index_usize, h, ← Nat.not_lt, eq_comm]

theorem index_mut_usize_ne_exhausted (s : Slice α) (i : Std.Usize) :
    s.index_mut_usize i ≠ .exhausted := by
  by_cases h : i.val < s.val.length <;> simp [index_mut_usize, lookup_eq, index_usize, h]

theorem index_mut_usize_back {s : Slice α} {i : Std.Usize} {x : α} {back}
    (loan : s.index_mut_usize i = .ok (x, back)) (y : α) :
    back x = s ∧ (back y).val.length = s.val.length ∧ (back y).val[i.val]? = some y ∧
      ∀ j, j ≠ i.val → (back y).val[j]? = s.val[j]? := by
  obtain ⟨h, rfl, rfl⟩ := index_mut_usize_eq_ok_iff.mp loan
  simp only [eq_iff_val_eq, set_val]
  refine ⟨List.set_getElem_self h, List.length_set, List.getElem?_set_self h, ?_⟩
  exact fun _ other => List.getElem?_set_ne (Ne.symm other)

end Slice

namespace core.option.Option

@[simp] theorem is_some_none : is_some (none : Option α) = false := rfl
@[simp] theorem is_some_some (x : α) : is_some (some x) = true := rfl
@[simp] theorem is_none_none : is_none (none : Option α) = true := rfl
@[simp] theorem is_none_some (x : α) : is_none (some x) = false := rfl

theorem is_some_eq_true_iff {x : Option α} : is_some x = true ↔ ∃ a, x = some a := by
  cases x <;> simp

theorem is_none_eq_true_iff {x : Option α} : is_none x = true ↔ x = none := by
  cases x <;> simp

theorem is_none_eq_not_is_some (x : Option α) : is_none x = !is_some x := by
  cases x <;> rfl

@[simp] theorem as_ref_eq_ok (x : Option α) : as_ref x = .ok x := rfl

@[simp] theorem clone_none (inst : core.clone.Clone α) :
    clone inst none = .ok none := rfl

theorem clone_some (inst : core.clone.Clone α) (x : α) :
    clone inst (some x) = some <$> inst.clone x := by
  cases h : inst.clone x <;> simp [clone, h]

@[simp] theorem clone_some_eq_ok_iff {inst : core.clone.Clone α} {x y : α} :
    clone inst (some x) = .ok (some y) ↔ inst.clone x = .ok y := by
  cases h : inst.clone x <;> simp [clone_some, h]

@[simp] theorem clone_some_ne_ok_none (inst : core.clone.Clone α) (x : α) :
    clone inst (some x) ≠ .ok none := by
  cases h : inst.clone x <;> simp [clone_some, h]

@[simp] theorem clone_some_eq_fail_iff {inst : core.clone.Clone α} {x : α} {e : Error} :
    clone inst (some x) = .fail e ↔ inst.clone x = .fail e := by
  cases h : inst.clone x <;> simp [clone_some, h]

@[simp] theorem clone_some_eq_exhausted_iff {inst : core.clone.Clone α} {x : α} :
    clone inst (some x) = .exhausted ↔ inst.clone x = .exhausted := by
  cases h : inst.clone x <;> simp [clone_some, h]

theorem clone_eq_self_iff {inst : core.clone.Clone α} {x : Option α} :
    clone inst x = .ok x ↔ ∀ a, x = some a → inst.clone a = .ok a := by
  cases x <;> simp

end core.option.Option

@[simp] theorem core.clone.impls.CloneI32.clone_eq (x : Std.I32) :
    core.clone.impls.CloneI32.clone x = x := rfl

@[simp] theorem core.clone.impls.CloneUsize.clone_eq (x : Std.Usize) :
    core.clone.impls.CloneUsize.clone x = x := rfl

@[simp] theorem core.clone.CloneU8_clone (x : Std.U8) :
    core.clone.CloneU8.clone x = .ok x := rfl

namespace alloc.vec

theorem Vec.pop_eq (v : Vec α) :
    v.pop = .ok (v.val.getLast?, ⟨v.val.dropLast, by
      rw [List.length_dropLast]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.bound⟩) := by
  simp [Vec.pop, Slice.eq_iff_val_eq]

@[simp] theorem Vec.pop_empty (α : Type u) :
    (Vec.new α).pop = .ok (none, Vec.new α) := rfl

theorem Vec.pop_snoc (v : Vec α) (x : α)
    (h : (v.val ++ [x]).length < UScalarTy.Usize.size) :
    Vec.pop ⟨v.val ++ [x], h⟩ = .ok (some x, v) := by
  simp [Vec.pop_eq, Slice.eq_iff_val_eq]

@[simp] theorem Vec.new_val (α : Type u) : (Vec.new α).val = [] := rfl
@[simp] theorem Vec.deref_eq (v : Vec α) : v.deref = v := rfl
@[simp] theorem Vec.len_val (v : Vec α) : v.len.val = v.val.length := v.view.length
@[simp] theorem Vec.is_empty_new (α : Type u) : (Vec.new α).is_empty = .ok true := rfl

theorem Vec.len_eq_zero_iff {v : Vec α} :
    v.len.val = 0 ↔ v = Vec.new α := by
  rw [len_val, List.length_eq_zero_iff, Slice.eq_iff_val_eq, new_val]

theorem Vec.is_empty_eq_ok_iff {v : Vec α} {b : Bool} :
    v.is_empty = .ok b ↔ v.val.isEmpty = b := by
  simp only [Vec.is_empty, len_val, Result.ok.injEq]
  cases v.val <;> simp

theorem Vec.is_empty_eq_ok_true_iff {v : Vec α} :
    v.is_empty = .ok true ↔ v.len.val = 0 := by
  simp [is_empty_eq_ok_iff, List.isEmpty_iff]

theorem Vec.is_empty_eq_ok_false_iff {v : Vec α} :
    v.is_empty = .ok false ↔ 0 < v.len.val := by
  simp [is_empty_eq_ok_iff, List.isEmpty_eq_false_iff, List.length_pos_iff]

@[simp] theorem Vec.is_empty_ne_fail (v : Vec α) (e : Error) :
    v.is_empty ≠ .fail e := by simp [Vec.is_empty]

@[simp] theorem Vec.is_empty_ne_exhausted (v : Vec α) :
    v.is_empty ≠ .exhausted := by simp [Vec.is_empty]

@[simp] theorem Vec.index_usize_eq (v : Vec α) (i : Std.Usize) :
    v.index (core.slice.index.SliceIndexUsizeSlice α) i = v.deref.index_usize i := v.lookup_eq i

@[simp] theorem Vec.index_mut_usize_eq (v : Vec α) (i : Std.Usize) :
    v.index_mut (core.slice.index.SliceIndexUsizeSlice α) i = v.deref.index_mut_usize i := rfl

/-- The element-count limit for this target. This is also the ZST capacity
    bound. It is independent of the nonzero-element byte bound. -/
theorem usize_length_iff_le_max {len : Nat} :
    len < UScalarTy.Usize.size ↔ len ≤ 18446744073709551615 := by
  change len < 18446744073709551615 + 1 ↔ _
  exact Nat.lt_succ_iff

/-- Arithmetic implication from a non-ZST live byte bound, for example from
    the stronger bound on the actual capacity. The element count alone does
    not give the byte bound for a non-ZST. -/
theorem usize_length_of_nonzero_byte_bound {len elemBytes : Nat}
    (nonzero : 0 < elemBytes) (bytes : len * elemBytes ≤ 9223372036854775807) :
    len < UScalarTy.Usize.size :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right len nonzero) bytes) (by decide)

theorem Vec.push_eq_ok_iff {v out : Vec α} {x : α} :
    v.push x = .ok out ↔ out.val = v.val ++ [x] := by
  constructor
  · intro h
    unfold push at h
    split at h
    · simpa using congrArg Slice.val (Result.ok.inj h).symm
    · contradiction
  · intro h
    have fits : v.val.length + 1 < UScalarTy.Usize.size := by
      simpa [h] using out.bound
    simp [push, fits, Slice.eq_iff_val_eq, h]

theorem Vec.push_of_lt (v : Vec α) (x : α)
    (h : v.val.length + 1 < UScalarTy.Usize.size) :
    v.push x = .ok ⟨v.val ++ [x], by simpa using h⟩ := push_eq_ok_iff.mpr rfl

theorem Vec.push_eq_fail_iff {v : Vec α} {x : α} {e : Error} :
    v.push x = .fail e ↔ UScalarTy.Usize.size ≤ v.val.length + 1 ∧ e = .maximumSizeExceeded := by
  by_cases h : v.val.length + 1 < UScalarTy.Usize.size
  · simp [push, h, Nat.not_le_of_lt h]
  · simp [push, h, Nat.le_of_not_gt h, eq_comm]

theorem Vec.push_eq_size_error_iff {v : Vec α} {x : α} :
    v.push x = .fail .maximumSizeExceeded ↔ v.val.length = 18446744073709551615 := by
  simp only [push_eq_fail_iff, and_true, eq_self]
  change 18446744073709551615 + 1 ≤ v.val.length + 1 ↔ _
  have h := usize_length_iff_le_max.mp v.bound
  exact ⟨fun tooLong => Nat.le_antisymm h (Nat.le_of_succ_le_succ tooLong),
    fun equal => equal ▸ Nat.le_refl _⟩

@[simp] theorem Vec.push_ne_exhausted (v : Vec α) (x : α) : v.push x ≠ .exhausted := by
  unfold push
  split <;> simp

/-- Ordered, pointwise successful cloning. Every source element has one
    corresponding output element; the relation does not call `cloneElements`. -/
inductive ClonesTo (inst : core.clone.Clone α) : List α → List α → Prop
  | nil : ClonesTo inst [] []
  | cons (head : inst.clone x = .ok y) (tail : ClonesTo inst xs ys) :
      ClonesTo inst (x :: xs) (y :: ys)

theorem ClonesTo.length_eq {inst : core.clone.Clone α} {xs ys : List α}
    (h : ClonesTo inst xs ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ClonesTo.getElem? {inst : core.clone.Clone α} {xs ys : List α}
    (h : ClonesTo inst xs ys) {i : Nat} {x : α} (atIndex : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ inst.clone x = .ok y := by
  induction h generalizing i with
  | nil => simp at atIndex
  | cons head _ ih =>
    cases i with
    | zero => simp at atIndex; exact ⟨_, rfl, atIndex ▸ head⟩
    | succ i => exact ih atIndex

/-- `stop` is observed at the first element after an all-successful prefix.
    The suffix after that element is unconstrained. Used with `fail` and
    `exhausted` to characterize the first unsuccessful element. -/
def CloneStopsAt (inst : core.clone.Clone α) (xs : List α) (stop : Result α) : Prop :=
  ∃ before copied x after,
    xs = before ++ x :: after ∧ ClonesTo inst before copied ∧ inst.clone x = stop

theorem cloneElements_eq_ok_iff {inst : core.clone.Clone α} {xs ys : List α} :
    cloneElements inst xs = .ok ys ↔ ClonesTo inst xs ys := by
  constructor
  · induction xs generalizing ys with
    | nil =>
      intro h
      cases h
      exact .nil
    | cons x xs ih =>
      intro h
      cases hx : inst.clone x with
      | ok y =>
        cases ht : cloneElements inst xs with
        | ok zs =>
          simp [cloneElements, hx, ht] at h
          exact h ▸ .cons hx (ih ht)
        | fail _ => simp [cloneElements, hx, ht] at h
        | exhausted => simp [cloneElements, hx, ht] at h
      | fail _ => simp [cloneElements, hx] at h
      | exhausted => simp [cloneElements, hx] at h
  · intro h
    induction h with
    | nil => rfl
    | cons head _ ih => simp [cloneElements, head, ih]

theorem ClonesTo.self_iff {inst : core.clone.Clone α} {xs : List α} :
    ClonesTo inst xs xs ↔ ∀ x ∈ xs, inst.clone x = .ok x := by
  induction xs with
  | nil => simp [ClonesTo.nil]
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | cons head tail =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact head
        · exact ih.mp tail y hy
    · intro h
      exact .cons (h x List.mem_cons_self)
        (ih.mpr (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem cloneElements_eq_self_iff {inst : core.clone.Clone α} {xs : List α} :
    cloneElements inst xs = .ok xs ↔ ∀ x ∈ xs, inst.clone x = .ok x :=
  cloneElements_eq_ok_iff.trans ClonesTo.self_iff

theorem cloneElements_append_of_clonesTo {inst : core.clone.Clone α} {xs ys : List α}
    (h : ClonesTo inst xs ys) (suffix : List α) :
    cloneElements inst (xs ++ suffix) = (ys ++ ·) <$> cloneElements inst suffix := by
  induction h with
  | nil => cases ht : cloneElements inst suffix <;> simp [ht]
  | cons head _ ih =>
    cases ht : cloneElements inst suffix <;> simp [cloneElements, head, ih, ht]

theorem cloneElements_eq_fail_iff {inst : core.clone.Clone α} {xs : List α} {e : Error} :
    cloneElements inst xs = .fail e ↔ CloneStopsAt inst xs (.fail e) := by
  constructor
  · induction xs with
    | nil => simp [cloneElements]
    | cons x xs ih =>
      intro h
      cases hx : inst.clone x with
      | ok y =>
        cases ht : cloneElements inst xs <;> simp [cloneElements, hx, ht] at h
        obtain ⟨before, copied, stop, after, he, hc, hf⟩ := ih (h ▸ ht)
        exact ⟨x :: before, y :: copied, stop, after, congrArg (x :: ·) he, .cons hx hc, hf⟩
      | fail _ =>
        simp [cloneElements, hx] at h
        exact ⟨[], [], x, xs, rfl, .nil, h ▸ hx⟩
      | exhausted => simp [cloneElements, hx] at h
  · rintro ⟨before, copied, stop, after, rfl, hc, hf⟩
    rw [cloneElements_append_of_clonesTo hc]
    simp [cloneElements, hf]

theorem cloneElements_eq_exhausted_iff {inst : core.clone.Clone α} {xs : List α} :
    cloneElements inst xs = .exhausted ↔ CloneStopsAt inst xs .exhausted := by
  constructor
  · induction xs with
    | nil => simp [cloneElements]
    | cons x xs ih =>
      intro h
      cases hx : inst.clone x with
      | ok y =>
        cases ht : cloneElements inst xs <;> simp [cloneElements, hx, ht] at h
        obtain ⟨before, copied, stop, after, he, hc, hf⟩ := ih ht
        exact ⟨x :: before, y :: copied, stop, after, congrArg (x :: ·) he, .cons hx hc, hf⟩
      | fail _ => simp [cloneElements, hx] at h
      | exhausted => exact ⟨[], [], x, xs, rfl, .nil, hx⟩
  · rintro ⟨before, copied, stop, after, rfl, hc, hf⟩
    rw [cloneElements_append_of_clonesTo hc]
    simp [cloneElements, hf]

theorem CloneVec.clone_eq_ok_iff {inst : core.clone.Clone α} {v out : Vec α} :
    CloneVec.clone inst v = .ok out ↔ ClonesTo inst v.val out.val := by
  rw [← cloneElements_eq_ok_iff]
  unfold CloneVec.clone
  split <;> simp_all [← copyElements_eq, Slice.eq_iff_val_eq]

theorem CloneVec.clone_eq_fail_iff {inst : core.clone.Clone α} {v : Vec α} {e : Error} :
    CloneVec.clone inst v = .fail e ↔ CloneStopsAt inst v.val (.fail e) := by
  rw [← cloneElements_eq_fail_iff]
  unfold CloneVec.clone
  split <;> simp_all [← copyElements_eq]

theorem CloneVec.clone_eq_exhausted_iff {inst : core.clone.Clone α} {v : Vec α} :
    CloneVec.clone inst v = .exhausted ↔ CloneStopsAt inst v.val .exhausted := by
  rw [← cloneElements_eq_exhausted_iff]
  unfold CloneVec.clone
  split <;> simp_all [← copyElements_eq]

theorem CloneVec.clone_eq_self_iff {inst : core.clone.Clone α} {v : Vec α} :
    CloneVec.clone inst v = .ok v ↔ ∀ x ∈ v.val, inst.clone x = .ok x :=
  clone_eq_ok_iff.trans ClonesTo.self_iff

@[simp] theorem CloneVec.clone_new (inst : core.clone.Clone α) :
    CloneVec.clone inst (Vec.new α) = .ok (Vec.new α) := by
  exact clone_eq_self_iff.mpr (by simp [Vec.new])

theorem Vec.extend_from_slice_eq_ok_iff {inst : core.clone.Clone α} {v out : Vec α}
    {s : Slice α} :
    v.extend_from_slice inst s = .ok out ↔
      v.val.length + s.val.length < UScalarTy.Usize.size ∧
      ∃ ys, ClonesTo inst s.val ys ∧ out.val = v.val ++ ys := by
  simp only [← cloneElements_eq_ok_iff]
  by_cases fits : v.val.length + s.val.length < UScalarTy.Usize.size
  · simp only [extend_from_slice, len_val, Slice.len_val, dite_eq_left fits]
    split
    · simp_all [← copyElements_eq, Slice.eq_iff_val_eq, eq_comm]
    · simp_all [← copyElements_eq]
    · simp_all [← copyElements_eq]
  · simp [extend_from_slice, fits]

theorem Vec.extend_from_slice_eq_fail_iff {inst : core.clone.Clone α} {v : Vec α}
    {s : Slice α} {e : Error} :
    v.extend_from_slice inst s = .fail e ↔
      (UScalarTy.Usize.size ≤ v.val.length + s.val.length ∧ e = .maximumSizeExceeded) ∨
      (v.val.length + s.val.length < UScalarTy.Usize.size ∧ CloneStopsAt inst s.val (.fail e)) := by
  rw [← cloneElements_eq_fail_iff]
  by_cases fits : v.val.length + s.val.length < UScalarTy.Usize.size
  · simp only [extend_from_slice, len_val, Slice.len_val, dite_eq_left fits, Nat.not_le_of_lt fits,
      false_and, false_or]
    split <;> simp_all [← copyElements_eq]
  · simp [extend_from_slice, fits, Nat.le_of_not_gt fits, eq_comm]

theorem Vec.extend_from_slice_eq_exhausted_iff {inst : core.clone.Clone α} {v : Vec α}
    {s : Slice α} :
    v.extend_from_slice inst s = .exhausted ↔
      v.val.length + s.val.length < UScalarTy.Usize.size ∧ CloneStopsAt inst s.val .exhausted := by
  rw [← cloneElements_eq_exhausted_iff]
  by_cases fits : v.val.length + s.val.length < UScalarTy.Usize.size
  · simp only [extend_from_slice, len_val, Slice.len_val, dite_eq_left fits]
    split <;> simp_all [← copyElements_eq]
  · simp [extend_from_slice, fits]

theorem Vec.extend_from_slice_of_identity {inst : core.clone.Clone α} {v out : Vec α}
    {s : Slice α} (h : ∀ x ∈ s.val, inst.clone x = .ok x)
    (fits : v.val.length + s.val.length < UScalarTy.Usize.size)
    (out_eq : out.val = v.val ++ s.val) :
    v.extend_from_slice inst s = .ok out :=
  extend_from_slice_eq_ok_iff.mpr ⟨fits, s.val, ClonesTo.self_iff.mpr h, out_eq⟩

@[simp] theorem Vec.extend_from_slice_empty (inst : core.clone.Clone α) (v : Vec α)
    {s : Slice α} (h : s.val = []) : v.extend_from_slice inst s = .ok v := by
  apply extend_from_slice_eq_ok_iff.mpr
  exact ⟨by simpa [h] using v.bound, [], h.symm ▸ ClonesTo.nil, by simp⟩

end alloc.vec

namespace alloc.slice.Slice

theorem to_vec_eq_ok_iff {inst : core.clone.Clone α} {s : Slice α} {out : alloc.vec.Vec α} :
    to_vec inst s = .ok out ↔ alloc.vec.ClonesTo inst s.val out.val :=
  alloc.vec.CloneVec.clone_eq_ok_iff

theorem to_vec_eq_fail_iff {inst : core.clone.Clone α} {s : Slice α} {e : Error} :
    to_vec inst s = .fail e ↔ alloc.vec.CloneStopsAt inst s.val (.fail e) :=
  alloc.vec.CloneVec.clone_eq_fail_iff

theorem to_vec_eq_exhausted_iff {inst : core.clone.Clone α} {s : Slice α} :
    to_vec inst s = .exhausted ↔ alloc.vec.CloneStopsAt inst s.val .exhausted :=
  alloc.vec.CloneVec.clone_eq_exhausted_iff

theorem to_vec_eq_self_iff {inst : core.clone.Clone α} {s : Slice α} :
    to_vec inst s = .ok s ↔ ∀ x ∈ s.val, inst.clone x = .ok x :=
  alloc.vec.CloneVec.clone_eq_self_iff

end alloc.slice.Slice

namespace core.slice.iter

@[simp] theorem iter_eq_ok (s : Slice α) : core.slice.Slice.iter s = .ok ⟨s.val⟩ := rfl

@[simp] theorem into_iter_eq_ok (s : Slice α) :
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s =
      .ok ⟨s.val⟩ := rfl

@[simp] theorem IteratorSliceIter.next_nil :
    next (⟨[]⟩ : Iter α) = .ok (none, ⟨[]⟩) := rfl

@[simp] theorem IteratorSliceIter.next_cons (x : α) (xs : List α) :
    next (⟨x :: xs⟩ : Iter α) = .ok (some x, ⟨xs⟩) := rfl

theorem IteratorSliceIter.next_eq_some_iff {it tail : Iter α} {x : α} :
    next it = .ok (some x, tail) ↔ it.remaining = x :: tail.remaining := by
  obtain ⟨xs⟩ := it
  obtain ⟨ys⟩ := tail
  cases xs <;> simp [next, Iter.mk.injEq]

theorem IteratorSliceIter.next_eq_none_iff {it tail : Iter α} :
    next it = .ok (none, tail) ↔ it.remaining = [] ∧ it = tail := by
  obtain ⟨xs⟩ := it
  cases xs <;> simp [next]

theorem IteratorSliceIter.next_ne_fail (it : Iter α) (e : Error) :
    next it ≠ .fail e := by
  obtain ⟨xs⟩ := it
  cases xs <;> simp

theorem IteratorSliceIter.next_ne_exhausted (it : Iter α) :
    next it ≠ .exhausted := by
  obtain ⟨xs⟩ := it
  cases xs <;> simp

/-- Each continuing step leaves exactly the suffix after the old head.
    In particular an empty iterator cannot continue. The accumulator is
    unrestricted. This describes the state boundary of a body execution;
    the caller is responsible for any reads performed within its body. -/
def ScanAdvances (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)) : Prop :=
  ∀ ⦃start rest⦄, body start = .ok (.cont rest) →
    ∃ x, start.1.remaining = x :: rest.1.remaining

/-- The `cont` steps only, in order. Each head is the observation of one
    `next` from the current iterator to the continuation's iterator. The
    final body execution, which may itself inspect a head, is separate. -/
inductive ScanPrefix (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)) :
    Iter α × σ → List α → Iter α × σ → Prop
  | nil (start) : ScanPrefix body start [] start
  | cons (next : IteratorSliceIter.next start.1 = .ok (some x, middle.1))
      (step : body start = .ok (.cont middle)) (tail : ScanPrefix body middle xs last) :
      ScanPrefix body start (x :: xs) last

theorem ScanPrefix.remaining_append {body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)}
    {start heads last} (trace : ScanPrefix body start heads last) :
    start.1.remaining = heads ++ last.1.remaining := by
  induction trace with
  | nil => rfl
  | cons head _ _ ih => rw [IteratorSliceIter.next_eq_some_iff.mp head, ih]; rfl

theorem ScanPrefix.runs {body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)}
    {start heads last n r} (trace : ScanPrefix body start heads last) (rest : Runs body last n r) :
    Runs body start (n + heads.length) r := by
  induction trace with
  | nil => exact rest
  | cons _ step _ ih => exact .cont step (ih rest)

/-- A run has a prefix of one-head continuations followed by exactly one
    terminating body execution. There is no following `next` by the loop. -/
theorem runs_iff_scan_prefix
    {body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)}
    (advance : ScanAdvances body) {start n r} :
    Runs body start n r ↔
      ∃ heads last, ScanPrefix body start heads last ∧ n = heads.length + 1 ∧
        ((∃ y, body last = .ok (.done y) ∧ r = .ok y) ∨
         (∃ e, body last = .fail e ∧ r = .fail e)) := by
  constructor
  · intro run
    induction run with
    | done step => exact ⟨[], _, .nil _, rfl, .inl ⟨_, step, rfl⟩⟩
    | fail step => exact ⟨[], _, .nil _, rfl, .inr ⟨_, step, rfl⟩⟩
    | cont step _ ih =>
      obtain ⟨heads, last, trace, rfl, terminal⟩ := ih
      obtain ⟨x, head⟩ := advance step
      exact ⟨x :: heads, last, .cons (IteratorSliceIter.next_eq_some_iff.mpr head) step trace,
        rfl, terminal⟩
  · rintro ⟨heads, last, trace, rfl, ⟨y, step, rfl⟩ | ⟨e, step, rfl⟩⟩
    · simpa only [Nat.add_comm] using trace.runs (.done step)
    · simpa only [Nat.add_comm] using trace.runs (.fail step)

/-- Every state has a finite run with at most one continuation per live
    element and one final body execution. At empty, `advance` rules out
    `cont`, and `noExhaustion` leaves only `done` and `fail`. -/
theorem scan_runs
    {body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)}
    (advance : ScanAdvances body) (noExhaustion : ∀ s, body s ≠ .exhausted)
    (start : Iter α × σ) :
    ∃ n r, n ≤ start.1.remaining.length + 1 ∧ Runs body start n r ∧ r ≠ .exhausted := by
  obtain ⟨⟨xs⟩, acc⟩ := start
  induction xs generalizing acc with
  | nil =>
    cases step : body (⟨[]⟩, acc) with
    | ok flow =>
      cases flow with
      | cont _ =>
        obtain ⟨_, head⟩ := advance step
        contradiction
      | done y =>
        exact ⟨1, .ok y, Nat.le_refl _, .done step, by simp⟩
    | fail e => exact ⟨1, .fail e, Nat.le_refl _, .fail step, by simp⟩
    | exhausted => exact (noExhaustion _ step).elim
  | cons x xs ih =>
    have oneFits : 1 ≤ (x :: xs).length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    cases step : body (⟨x :: xs⟩, acc) with
    | ok flow =>
      cases flow with
      | cont next =>
        obtain ⟨⟨ys⟩, acc'⟩ := next
        obtain ⟨_, head⟩ := advance step
        have htail : xs = ys := (List.cons.inj head).2
        subst ys
        obtain ⟨n, r, hn, run, terminal⟩ := ih acc'
        exact ⟨n + 1, r, Nat.succ_le_succ hn, .cont step run, terminal⟩
      | done y =>
        exact ⟨1, .ok y, oneFits, .done step, by simp⟩
    | fail e => exact ⟨1, .fail e, oneFits, .fail step, by simp⟩
    | exhausted => exact (noExhaustion _ step).elim

@[simp] theorem scan_steps (start : Iter α × σ) :
    LoopBound.steps start = start.1.remaining.length + 1 := rfl

theorem loop_scan_runs
    {body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)}
    (advance : ScanAdvances body) (noExhaustion : ∀ s, body s ≠ .exhausted)
    (start : Iter α × σ) :
    ∃ n, n ≤ start.1.remaining.length + 1 ∧
      Runs body start n (loop body start) ∧ loop body start ≠ .exhausted := by
  obtain ⟨n, r, hn, run, terminal⟩ := scan_runs advance noExhaustion start
  have computation : loop body start = r := run.iterate_eq hn
  rw [computation]
  exact ⟨n, hn, run, terminal⟩

theorem loop_scan_ne_exhausted
    {body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)}
    (advance : ScanAdvances body) (noExhaustion : ∀ s, body s ≠ .exhausted)
    (start : Iter α × σ) : loop body start ≠ .exhausted :=
  (loop_scan_runs advance noExhaustion start).elim fun _ h => h.2.2

theorem loop_scan_eq_done
    {body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)} {start y}
    (step : body start = .ok (.done y)) : loop body start = .ok y := by
  change iterate body (start.1.remaining.length + 1) start = .ok y
  simp only [iterate, step]

theorem loop_scan_eq_fail
    {body : Iter α × σ → Result (ControlFlow (Iter α × σ) β)} {start e}
    (step : body start = .fail e) : loop body start = .fail e := by
  change iterate body (start.1.remaining.length + 1) start = .fail e
  simp only [iterate, step]

end core.slice.iter

section
open alloc.vec
open core.slice.iter

private def successorClone : core.clone.Clone Nat := { clone := fun n => .ok (n + 1) }

private def interruptedClone : core.clone.Clone Nat :=
  { clone := fun n => match n with
    | 1 => .fail .panic
    | 2 => .exhausted
    | _ => .ok n }

example : Vec.new Nat = ⟨[], by decide⟩ := rfl
example : (Vec.new Nat).len = ⟨0, by decide⟩ := rfl
example : (Vec.new Nat).is_empty = .ok true := rfl
example : Vec.deref (⟨[4, 8], by decide⟩ : Vec Nat) = ⟨[4, 8], by decide⟩ := rfl
example : Vec.is_empty (⟨[4], by decide⟩ : Vec Nat) = .ok false := rfl
example : Vec.push (⟨[4, 8], by decide⟩ : Vec Nat) 9 = .ok ⟨[4, 8, 9], by decide⟩ := rfl
example :
    Vec.index (core.slice.index.SliceIndexUsizeSlice Nat) ⟨[4, 8], by decide⟩
      ⟨1, by decide⟩ = .ok 8 := rfl
example :
    Vec.index (core.slice.index.SliceIndexUsizeSlice Nat) ⟨[4, 8], by decide⟩
      ⟨2, by decide⟩ = .fail .arrayOutOfBounds := rfl
example : Slice.index_usize (⟨[], by decide⟩ : Slice Nat) ⟨0, by decide⟩ =
    .fail .arrayOutOfBounds := rfl
example : Slice.index_usize (⟨[4], by decide⟩ : Slice Nat)
    ⟨18446744073709551615, by decide⟩ = .fail .arrayOutOfBounds := rfl

example : CloneVec.clone successorClone ⟨[4, 8], by decide⟩ = .ok ⟨[5, 9], by decide⟩ := rfl
example : CloneVec.clone interruptedClone ⟨[0, 1, 2], by decide⟩ = .fail .panic := rfl
example : CloneVec.clone interruptedClone ⟨[0, 2, 1], by decide⟩ = .exhausted := rfl
example : Vec.extend_from_slice successorClone ⟨[8], by decide⟩ ⟨[4, 9], by decide⟩ =
    .ok ⟨[8, 5, 10], by decide⟩ := rfl
example : Vec.extend_from_slice interruptedClone ⟨[8], by decide⟩ ⟨[0, 1, 2], by decide⟩ =
    .fail .panic := rfl
example : alloc.slice.Slice.to_vec interruptedClone ⟨[], by decide⟩ =
    .ok ⟨[], by decide⟩ := rfl
example : alloc.slice.Slice.to_vec successorClone ⟨[8, 4], by decide⟩ =
    .ok ⟨[9, 5], by decide⟩ := rfl

example : core.option.Option.as_ref (some 1) = .ok (some 1) := rfl
example : core.option.Option.as_ref (none : Option Nat) = .ok none := rfl
example : core.option.Option.is_some (some 1) = true := rfl
example : core.option.Option.is_none (none : Option Nat) = true := rfl
example : core.option.Option.clone interruptedClone none = .ok none := rfl
example : core.option.Option.clone successorClone (some 8) = .ok (some 9) := rfl
example : core.option.Option.clone interruptedClone (some 1) = .fail .panic := rfl
example : core.option.Option.clone interruptedClone (some 2) = .exhausted := rfl

example : core.slice.Slice.iter (⟨[4, 8], by decide⟩ : Slice Nat) = .ok ⟨[4, 8]⟩ := rfl
example : IteratorSliceIter.next (⟨[4, 8]⟩ : Iter Nat) = .ok (some 4, ⟨[8]⟩) := rfl
example : IteratorSliceIter.next (⟨[]⟩ : Iter Nat) = .ok (none, ⟨[]⟩) := rfl

private def scanControl (state : Iter Nat × List Nat) :
    Result (ControlFlow (Iter Nat × List Nat) (List Nat × Iter Nat)) := do
  let (item, rest) ← IteratorSliceIter.next state.1
  match item with
  | none | some 2 => return .done (state.2, rest)
  | some 0 => .fail .panic
  | some x => return .cont (rest, state.2 ++ [x])

-- The suffix following the stopping head is still available to a caller.
example : loop scanControl (⟨[4, 2, 0]⟩, []) = .ok ([4], ⟨[0]⟩) := rfl
example : loop scanControl (⟨[4, 8]⟩, []) = .ok ([4, 8], ⟨[]⟩) := rfl
example : loop scanControl (⟨[]⟩, []) = .ok ([], ⟨[]⟩) := rfl
example : loop scanControl (⟨[4, 0, 2]⟩, []) = .fail .panic := rfl

end
end Aeneas.Bounded
