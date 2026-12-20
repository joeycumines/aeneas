module
public import Aeneas.Bounded.Scalar

@[expose] public section
namespace Aeneas.Bounded

structure core.clone.Clone (α : Type u) where
  clone : α → Result α
  /-- Only identity clones may share immutable list storage. -/
  identity : Option (PLift (∀ x, clone x = .ok x)) := none

structure core.marker.Copy (α : Type u) where
  cloneInst : core.clone.Clone α

structure core.marker.StructuralPartialEq (α : Type u) where

def core.clone.impls.CloneBool.clone (x : Bool) := x
def core.clone.impls.CloneU8.clone (x : Std.U8) := x
def core.clone.impls.CloneU32.clone (x : Std.U32) := x
def core.clone.impls.CloneU64.clone (x : Std.U64) := x
def core.clone.CloneU8 : core.clone.Clone Std.U8 := ⟨.ok, some ⟨fun _ => rfl⟩⟩

inductive core.result.Result (α : Type u) (ε : Type v) where
  | Ok (value : α)
  | Err (error : ε)
deriving DecidableEq, Repr

def core.option.Option.is_none (x : Option α) := x.isNone
def core.option.Option.is_some (x : Option α) := x.isSome
def core.option.Option.as_ref (x : Option α) : Result (Option α) := .ok x

def core.option.Option.clone (inst : core.clone.Clone α) (x : Option α) : Result (Option α) :=
  match x with
  | none => .ok none
  | some y => do return some (← inst.clone y)

/-- Successive splits at increasing offsets share the reductions of earlier
    suffixes. Keep the list fixed in the recursive call. -/
def suffix (xs : List α) : Nat → List α
  | 0 => xs
  | n + 1 => (suffix xs n).tail

@[simp] theorem suffix_eq_drop (xs : List α) (n : Nat) : suffix xs n = xs.drop n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [suffix, ih, List.tail_drop]

/-- A canonical reverse view of live storage, so that repeated pushes can
    share the old prefix. The instance argument keeps list literals usable. -/
class ReverseView (xs : List α) where
  items : List α
  correct : items = xs.reverse
deriving DecidableEq, Repr

instance (xs : List α) : ReverseView xs := ⟨_, rfl⟩

instance (xs : List α) : Subsingleton (ReverseView xs) where
  allEq a b := by
    rcases a with ⟨_, rfl⟩
    rcases b with ⟨_, rfl⟩
    rfl

/-- A logical view of live elements, not a promise that every such list
    can be allocated. Users of this model must justify the byte layout
    and the growth policy on their use domain independently. -/
structure Slice (α : Type u) where
  val : List α
  bound : val.length < UScalarTy.Usize.size
  [view : ReverseView val]
deriving DecidableEq, Repr

def Slice.ofReverse (xs : List α) (h : xs.length < UScalarTy.Usize.size) : Slice α :=
  @Slice.mk α xs.reverse (by simpa using h) ⟨xs, (List.reverse_reverse xs).symm⟩

@[simp] theorem Slice.ofReverse_val (xs : List α) (h) :
    (Slice.ofReverse xs h).val = xs.reverse := rfl

@[simp] theorem Slice.view_items (s : Slice α) : s.view.items = s.val.reverse :=
  s.view.correct

def Slice.len (xs : Slice α) : Std.Usize := ⟨xs.val.length, xs.bound⟩

def Slice.index_usize (xs : Slice α) (i : Std.Usize) : Result α :=
  if h : i.val < xs.val.length then
    .ok ((suffix xs.val i.val).head (by
      simp only [suffix_eq_drop, ne_eq, List.drop_eq_nil_iff]
      exact Nat.not_le_of_lt h))
  else .fail .arrayOutOfBounds

def Slice.set (xs : Slice α) (i : Std.Usize) (value : α) : Slice α :=
  ⟨xs.val.set i.val value, by simpa using xs.bound⟩

/-- Check on taking the loan, not when the backward function runs.
    The borrower cannot resize the borrowed slice. -/
def Slice.index_mut_usize (xs : Slice α) (i : Std.Usize) : Result (α × (α → Slice α)) := do
  let x ← xs.index_usize i
  return (x, xs.set i)

structure core.slice.index.SliceIndex (α : Type u) (ι : Type v) (β : Type w) where
  index : Slice α → ι → Result β
  index_mut : Slice α → ι → Result (β × (β → Slice α))

def core.slice.index.SliceIndexUsizeSlice (α : Type u) :
    core.slice.index.SliceIndex α Std.Usize α := ⟨Slice.index_usize, Slice.index_mut_usize⟩

-- The first unvisited element is always at the head, including following a
-- break. A mutating `next` returns both the observation and the new iterator.
structure core.slice.iter.Iter (α : Type u) where
  remaining : List α
deriving DecidableEq, Repr

def core.slice.Slice.iter (xs : Slice α) : Result (core.slice.iter.Iter α) :=
  .ok ⟨xs.val⟩

def SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    (xs : Slice α) := core.slice.Slice.iter xs

def core.slice.iter.IteratorSliceIter.next (it : core.slice.iter.Iter α) :
    Result (Option α × core.slice.iter.Iter α) :=
  match it.remaining with
  | [] => .ok (none, it)
  | x :: xs => .ok (some x, ⟨xs⟩)

abbrev alloc.vec.Vec (α : Type u) := Slice α

namespace alloc.vec
def Vec.new (α : Type u) : Vec α := ⟨[], by change 0 < UScalarTy.Usize.size; decide⟩
def Vec.deref (v : Vec α) : Slice α := v
def Vec.len (v : Vec α) := Slice.len v
def Vec.is_empty (v : Vec α) : Result Bool := .ok v.val.isEmpty
def Vec.index (inst : core.slice.index.SliceIndex α ι β) (v : Vec α) (i : ι) := inst.index v i
def Vec.index_mut (inst : core.slice.index.SliceIndex α ι β) (v : Vec α) (i : ι) :=
  inst.index_mut v i

def Vec.push (v : Vec α) (x : α) : Result (Vec α) :=
  if h : v.view.items.length + 1 < UScalarTy.Usize.size then
    .ok (Slice.ofReverse (x :: v.view.items) h)
  else .fail .maximumSizeExceeded

/-- `Vec::pop` reads the old last element after decrementing the length.
    Consume the reverse view directly so a stack drain shares each tail. -/
def Vec.pop (v : Vec α) : Result (Option α × Vec α) :=
  .ok (v.view.items.head?, Slice.ofReverse v.view.items.tail (by
    rw [Slice.view_items, List.length_tail, List.length_reverse]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.bound))

-- Do not use List.mapM here: element cloning can fail, and the first
-- failure in forward order is observable.
def cloneElements (inst : core.clone.Clone α) : List α → Result (List α)
  | [] => .ok []
  | x :: xs => do
    let y ← inst.clone x
    let ys ← cloneElements inst xs
    return y :: ys

theorem cloneElements_length {inst : core.clone.Clone α} {xs ys}
    (h : cloneElements inst xs = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [cloneElements] at h; simp [← h]
  | cons x xs ih =>
    cases hx : inst.clone x <;> cases hxs : cloneElements inst xs <;>
      simp [cloneElements, hx, hxs] at h
    subst ys
    simp [ih hxs]

/-- Bulk copying is sound only with a witness for every element. Otherwise
    retain the original forward traversal, including the first failure. -/
def copyElements (inst : core.clone.Clone α) (xs : List α) : Result (List α) :=
  match inst.identity with
  | some _ => .ok xs
  | none => cloneElements inst xs

theorem copyElements_eq (inst : core.clone.Clone α) (xs : List α) :
    copyElements inst xs = cloneElements inst xs := by
  unfold copyElements
  split
  · rename_i h _
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [cloneElements, h.down, ← ih]; rfl
  · rfl

theorem copyElements_length {inst : core.clone.Clone α} {xs ys}
    (h : copyElements inst xs = .ok ys) : ys.length = xs.length :=
  cloneElements_length ((copyElements_eq inst xs).symm.trans h)

def CloneVec.clone (inst : core.clone.Clone α) (v : Vec α) : Result (Vec α) :=
  match h : copyElements inst v.val with
  | .ok ys => .ok ⟨ys, by rw [copyElements_length h]; exact v.bound⟩
  | .fail e => .fail e
  | .exhausted => .exhausted

def Vec.extend_from_slice (inst : core.clone.Clone α) (v : Vec α) (s : Slice α) :
    Result (Vec α) :=
  if h : v.view.items.length + s.val.length < UScalarTy.Usize.size then
    match hc : copyElements inst s.val with
    | .ok ys => .ok (Slice.ofReverse (ys.reverse ++ v.view.items) (by
      rw [List.length_append, List.length_reverse, copyElements_length hc, Nat.add_comm]
      exact h))
    | .fail e => .fail e
    | .exhausted => .exhausted
  else .fail .maximumSizeExceeded
end alloc.vec

def alloc.slice.Slice.to_vec (inst : core.clone.Clone α) (s : Slice α) :=
  alloc.vec.CloneVec.clone inst s

/-- Each translation step has to prove that its own budget suffices.
    A forward iterator includes a final call returning `None`. For increasing
    index loops we count representable indices including the initial index.
    The backend requires a bound instance instead of assuming all loops fit. -/
class LoopBound (α : Type u) where
  steps : α → Nat

instance : LoopBound (core.slice.iter.Iter α) where
  steps it := it.remaining.length + 1

instance : LoopBound Std.Usize where
  steps i := UScalarTy.Usize.size - i.val

instance [LoopBound α] : LoopBound (α × β) where
  steps state := LoopBound.steps state.1

-- Invariant arguments can still be part of the state, e.g. a flag
-- destructured inside the loop. Look past them for the cursor.
instance (priority := low) [LoopBound β] : LoopBound (α × β) where
  steps state := LoopBound.steps state.2

def loop [LoopBound α] (body : α → Result (ControlFlow α β)) (x : α) : Result β :=
  iterate body (LoopBound.steps x) x

end Aeneas.Bounded
