module
public import Aeneas.Bounded.Scalar
public import Aeneas.Bounded.Skew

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
def core.clone.impls.CloneI32.clone (x : Std.I32) := x
def core.clone.impls.CloneUsize.clone (x : Std.Usize) := x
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

/-- Canonical metadata for live storage. In particular, observing the length
between two pushes must not force the forward list at every intermediate
version. The instance argument keeps list literals usable. -/
class ReverseView (xs : List α) where
  blocks : Skew.Blocks α
  correct : blocks = Skew.build xs.reverse
  count : Nat
  length : count = xs.length
  /-- The index of the list itself: here the first element is the newest one. A borrow of the rest
      of a slice drops the elements before it from this index, without a walk from the front. -/
  ahead : Skew.Blocks α
  leads : ahead = Skew.build xs
deriving DecidableEq, Repr

instance instReverseView (xs : List α) : ReverseView xs := ⟨_, rfl, _, rfl, _, Skew.index_eq xs⟩

instance (xs : List α) : Subsingleton (ReverseView xs) where
  allEq a b := by
    rcases a with ⟨_, rfl, _, rfl, _, rfl⟩
    rcases b with ⟨_, rfl, _, rfl, _, rfl⟩
    rfl

/-- A logical view of live elements, not a promise that every such list
    can be allocated. Users of this model must justify the byte layout
    and the growth policy on their use domain independently. -/
structure Slice (α : Type u) where
  val : List α
  bound : val.length < UScalarTy.Usize.size
  [view : ReverseView val]
deriving DecidableEq, Repr

/-! ## The compiled representation

The kernel evaluates a field when something needs it. Compiled code evaluates every field when it
builds a value, so a sequence of pushes would build the forward list and both indices of each
intermediate vector, in quadratic time. Compiled code therefore keeps them as thunks.

Only the layout differs. The definitions above, and everything proved about them, are what they
would be without this section. The code generator replaces each projection by the function below
that reads the layout, and each function that builds a slice by one that writes it. It does not
replace a `match` on a slice or on its view, which would read the fields as they are declared:
an executable has to be checked for those with `Aeneas.Bounded.Layout.check`. -/

namespace Layout

structure View (α : Type u) where
  blocks : Thunk (Skew.Blocks α)
  count : Nat
  ahead : Thunk (Skew.Blocks α)

structure Owned (α : Type u) where
  val : Thunk (List α)
  view : View α

@[instance_reducible] unsafe def viewOf (xs : List α) : ReverseView xs :=
  unsafeCast (View.mk ⟨fun _ => Skew.build xs.reverse⟩ xs.length ⟨fun _ => Skew.build xs⟩)

@[instance_reducible] unsafe def makeView (xs : List α) (blocks : Skew.Blocks α) (_ : blocks = Skew.build xs.reverse)
    (count : Nat) (_ : count = xs.length) (ahead : Skew.Blocks α) (_ : ahead = Skew.build xs) :
    ReverseView xs :=
  unsafeCast (View.mk (.pure blocks) count (.pure ahead))

unsafe def blocksOf (xs : List α) (v : ReverseView xs) : Skew.Blocks α :=
  (unsafeCast v : View α).blocks.get
unsafe def countOf (xs : List α) (v : ReverseView xs) : Nat := (unsafeCast v : View α).count
unsafe def aheadOf (xs : List α) (v : ReverseView xs) : Skew.Blocks α :=
  (unsafeCast v : View α).ahead.get

unsafe def make (val : List α) (_ : val.length < UScalarTy.Usize.size) (view : ReverseView val) :
    Slice α :=
  unsafeCast (Owned.mk (.pure val) (unsafeCast view))
unsafe def valOf (s : Slice α) : List α := (unsafeCast s : Owned α).val.get
@[instance_reducible] unsafe def viewOfSlice (s : Slice α) : ReverseView s.val :=
  unsafeCast (unsafeCast s : Owned α).view

@[implemented_by blocksOf] def blocks (xs : List α) (v : ReverseView xs) := v.blocks
@[implemented_by countOf] def count (xs : List α) (v : ReverseView xs) := v.count
@[implemented_by aheadOf] def ahead (xs : List α) (v : ReverseView xs) := v.ahead
@[implemented_by valOf] def val (s : Slice α) := s.val
@[implemented_by viewOfSlice, instance_reducible] def view (s : Slice α) : ReverseView s.val := s.view

@[csimp] theorem blocks_eq : @ReverseView.blocks = @blocks := rfl
@[csimp] theorem count_eq : @ReverseView.count = @count := rfl
@[csimp] theorem ahead_eq : @ReverseView.ahead = @ahead := rfl
@[csimp] theorem val_eq : @Slice.val = @val := rfl
@[csimp] theorem view_eq : @Slice.view = @view := rfl

attribute [implemented_by makeView] ReverseView.mk
attribute [implemented_by viewOf] instReverseView
attribute [implemented_by make] Slice.mk

@[instance_reducible]
unsafe def decEq [DecidableEq α] : DecidableEq (Slice α) := fun a b =>
  if valOf a = valOf b then .isTrue lcProof else .isFalse lcProof
attribute [implemented_by decEq] instDecidableEqSlice

/-- A slice given by the index that a push extends. -/
unsafe def fromIndex (ts : Skew.Blocks α) (n : Nat) : Slice α :=
  let val : Thunk (List α) := ⟨fun _ => (Skew.unpack ts).reverse⟩
  unsafeCast (Owned.mk val ⟨.pure ts, n, ⟨fun _ => Skew.build val.get⟩⟩)

/-- A slice given by the index of its own elements. -/
unsafe def rest (ts : Skew.Blocks α) (n : Nat) : Slice α :=
  let val : Thunk (List α) := ⟨fun _ => Skew.unpack ts⟩
  unsafeCast (Owned.mk val ⟨⟨fun _ => Skew.build val.get.reverse⟩, n, .pure ts⟩)

unsafe def window (xs : List α) (n : Nat) : Slice α :=
  unsafeCast (Owned.mk (.pure xs)
    ⟨⟨fun _ => Skew.build xs.reverse⟩, n, ⟨fun _ => Skew.build xs⟩⟩)

unsafe def fromIndexProved (ts : Skew.Blocks α) (n : Nat) {live : List α}
    (_ : ts = Skew.build live.reverse) (_ : n = live.length) (_ : n < UScalarTy.Usize.size) :
    Slice α := fromIndex ts n

end Layout

/-- Materialize the forward list only for a consumer that needs it. In
particular, the proof argument `live` does not compute the new elements. The index and the length
are evaluated first: stored as computations, they would keep the vector they were computed from,
and with it every earlier one. -/
@[implemented_by Layout.fromIndexProved]
def Slice.fromIndex (ts : Skew.Blocks α) (n : Nat) {live : List α}
    (eq : ts = Skew.build live.reverse) (len : n = live.length)
    (h : n < UScalarTy.Usize.size) : Slice α :=
  match ts, n, eq, len, h with
  | [], 0, eq, len, h => make [] 0 eq len h
  | [], n + 1, eq, len, h => make [] n.succ eq len h
  | t :: ts, 0, eq, len, h => make (t :: ts) 0 eq len h
  | t :: ts, n + 1, eq, len, h => make (t :: ts) n.succ eq len h
where
  make (ts : Skew.Blocks α) (n : Nat) {live : List α} (eq : ts = Skew.build live.reverse)
      (len : n = live.length) (h : n < UScalarTy.Usize.size) : Slice α :=
    @Slice.mk α (Skew.unpack ts).reverse (by simpa [eq, ← len] using h)
      ⟨ts, by simp [eq], n, by simp [eq, len], _, Skew.index_eq _⟩

@[simp] theorem Slice.fromIndex_val (ts : Skew.Blocks α) (n : Nat) {live : List α}
    (eq : ts = Skew.build live.reverse) (len h) :
    (Slice.fromIndex ts n eq len h).val = live := by
  have made : (fromIndex.make ts n eq len h).val = live := by simp [fromIndex.make, eq]
  refine Eq.trans (congrArg Slice.val ?_) made
  cases ts <;> cases n <;> rfl

@[simp] theorem Slice.view_blocks (s : Slice α) : s.view.blocks = Skew.build s.val.reverse :=
  s.view.correct

@[simp] theorem Slice.view_count (s : Slice α) : s.view.count = s.val.length :=
  s.view.length

@[simp] theorem Slice.view_ahead (s : Slice α) : s.view.ahead = Skew.build s.val :=
  s.view.leads

def Slice.len (xs : Slice α) : Std.Usize := ⟨xs.view.count, by simpa using xs.bound⟩

@[simp] theorem Slice.len_val (s : Slice α) : s.len.val = s.val.length := s.view.length

def Slice.index_usize (xs : Slice α) (i : Std.Usize) : Result α :=
  if i.val < xs.len.val then
    match Skew.get xs.view.ahead i.val with
    | some x => .ok x
    | none => .fail .arrayOutOfBounds
  else .fail .arrayOutOfBounds

/-- Scalar indexing of a vector and mutable indexing use the index that a push extends. Borrowed
slices use the one above, which a borrow of the rest of a slice carries along. -/
def Slice.lookup (xs : Slice α) (i : Std.Usize) : Result α :=
  if i.val < xs.len.val then
    match Skew.get xs.view.blocks (xs.len.val - 1 - i.val) with
    | some x => .ok x
    | none => .fail .arrayOutOfBounds
  else .fail .arrayOutOfBounds

theorem Slice.lookup_eq (xs : Slice α) (i : Std.Usize) :
    xs.lookup i = xs.index_usize i := by
  by_cases h : i.val < xs.val.length
  · have rev : xs.val.reverse[xs.val.length - 1 - i.val]? = xs.val[i.val]? :=
      List.getElem?_reverse' (by omega)
    simp [lookup, index_usize, h, rev]
  · simp [lookup, index_usize, h]

private theorem reverse_set {xs : List α} {i : Nat} (h : i < xs.length) (x : α) :
    xs.reverse.set (xs.length - 1 - i) x = (xs.set i x).reverse := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.length_reverse, List.length_set] at hj
  rw [List.getElem_set, List.getElem_reverse, List.getElem_reverse, List.getElem_set]
  simp only [List.length_set]
  split <;> split <;> first | rfl | omega

def Slice.set (xs : Slice α) (i : Std.Usize) (value : α) : Slice α :=
  if h : i.val < xs.len.val then
    Slice.fromIndex (Skew.set xs.view.blocks (xs.len.val - 1 - i.val) value) xs.len.val
      (live := xs.val.set i.val value)
      (by simp only [len_val] at h; simp [reverse_set h]) (by simp) xs.len.bound
  else xs

@[simp] theorem Slice.set_val (xs : Slice α) (i : Std.Usize) (x : α) :
    (xs.set i x).val = xs.val.set i.val x := by
  unfold set
  split
  · exact fromIndex_val ..
  · rename_i h
    simp only [len_val] at h
    exact (List.set_eq_of_length_le (Nat.le_of_not_gt h)).symm

/-- Check on taking the loan, not when the backward function runs.
    The borrower cannot resize the borrowed slice. -/
def Slice.index_mut_usize (xs : Slice α) (i : Std.Usize) : Result (α × (α → Slice α)) := do
  let x ← xs.lookup i
  return (x, xs.set i)

structure core.slice.index.SliceIndex (α : Type u) (ι : Type v) (β : Type w) where
  index : Slice α → ι → Result β
  index_mut : Slice α → ι → Result (β × (β → Slice α))

def core.slice.index.SliceIndexUsizeSlice (α : Type u) :
    core.slice.index.SliceIndex α Std.Usize α := ⟨Slice.lookup, Slice.index_mut_usize⟩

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
def Vec.is_empty (v : Vec α) : Result Bool := .ok (v.len.val == 0)
def Vec.index (inst : core.slice.index.SliceIndex α ι β) (v : Vec α) (i : ι) := inst.index v i
def Vec.index_mut (inst : core.slice.index.SliceIndex α ι β) (v : Vec α) (i : ι) :=
  inst.index_mut v i

def Vec.push (v : Vec α) (x : α) : Result (Vec α) :=
  if h : v.len.val + 1 < UScalarTy.Usize.size then
    .ok (Slice.fromIndex (Skew.push x v.view.blocks) (v.len.val + 1)
      (live := v.val ++ [x]) (by simp [Skew.build]) (by simp [Vec.len]) h)
  else .fail .maximumSizeExceeded

/-- `Vec::pop` reads the old last element after decrementing the length.
    Consume the reverse view directly so a stack drain shares each tail. -/
def Vec.pop (v : Vec α) : Result (Option α × Vec α) :=
  let pair := Skew.pop v.view.blocks
  .ok (pair.1, Slice.fromIndex pair.2 (v.len.val - 1) (live := v.val.dropLast)
    (by simp [pair, ← List.tail_reverse]) (by simp [Vec.len])
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.len.bound))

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
  if h : v.len.val + s.len.val < UScalarTy.Usize.size then
    match hc : copyElements inst s.val with
    | .ok ys => .ok (Slice.fromIndex (ys.reverse.foldr Skew.push v.view.blocks)
        (v.len.val + s.len.val) (live := v.val ++ ys)
        (by simp [Skew.build_append]) (by simp [Vec.len, copyElements_length hc]) h)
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
