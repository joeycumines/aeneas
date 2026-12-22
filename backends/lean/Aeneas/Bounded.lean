module
public import Aeneas.Bounded.Array
public import Aeneas.Bounded.Discriminant
public import Aeneas.Bounded.Format
public import Aeneas.Bounded.Slice
public import Aeneas.Bounded.String
public import Aeneas.Tactic.Elab.TraitDefault.Init

@[expose] public section
namespace Aeneas.Bounded

/-- As in `core/src/default.rs`, the constructor belongs to the
implementation. Keep the entire result, including possible failure. -/
structure core.default.Default (Self : Type u) where
  default : Result Self

structure core.cmp.PartialEq (α : Type u) (β : Type v) where
  eq : α → β → Result Bool
  ne : α → β → Result Bool := fun x y => do return !(← eq x y)

/-- `core/src/slice/cmp.rs:355–362` compares the element on the left.
    Even a non-symmetric or fallible implementation must observe this
    order and stop at the first match or failure. -/
def core.slice.containsFrom (cmp : core.cmp.PartialEq α α) (x : α) : List α → Result Bool
  | [] => .ok false
  | y :: ys => do
    if ← cmp.eq y x then .ok true else containsFrom cmp x ys

def core.slice.Slice.contains (cmp : core.cmp.PartialEq α α) (s : Slice α) (x : α) : Result Bool :=
  core.slice.containsFrom cmp x s.val

def core.cmp.PartialEqUsize : core.cmp.PartialEq Std.Usize Std.Usize :=
  { eq := fun a b => .ok (decide (a = b)) }

def core.cmp.PartialEqU32 : core.cmp.PartialEq Std.U32 Std.U32 :=
  { eq := fun a b => .ok (decide (a = b)) }

def core.str.traits.PartialEqStr : core.cmp.PartialEq Str Str := ⟨Str.eq, Str.ne⟩
def alloc.string.PartialEqString : core.cmp.PartialEq alloc.string.String alloc.string.String :=
  ⟨Str.eq, Str.ne⟩
def alloc.string.PartialEqStr : core.cmp.PartialEq alloc.string.String Str := ⟨Str.eq, Str.ne⟩

@[trait_default]
def core.cmp.PartialEq.ne.trait_default (inst : core.cmp.PartialEq α β)
    (x : α) (y : β) : Result Bool := do
  return !(← inst.eq x y)

-- A shared borrow has the representation of its referent. Forward both
-- operations: the Rust implementation may override `ne`.
def core.cmp.impls.PartialEqShared.eq (inst : core.cmp.PartialEq α β)
    (x : α) (y : β) : Result Bool := inst.eq x y

def core.cmp.impls.PartialEqShared.ne (inst : core.cmp.PartialEq α β)
    (x : α) (y : β) : Result Bool := inst.ne x y

structure core.cmp.Eq (α : Type u) where
  partialEqInst : core.cmp.PartialEq α α
  assert_fields_are_eq : α → Result Unit := fun _ => .ok ()

@[trait_default]
def core.cmp.Eq.assert_fields_are_eq.default (_ : core.cmp.Eq α) (_ : α) :
    Result Unit := .ok ()

end Aeneas.Bounded
