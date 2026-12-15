module
public import Aeneas.Bounded.Array
public import Aeneas.Bounded.Discriminant
public import Aeneas.Bounded.Format
public import Aeneas.Bounded.Slice
public import Aeneas.Tactic.Elab.TraitDefault.Init

@[expose] public section
namespace Aeneas.Bounded

structure core.cmp.PartialEq (α : Type u) (β : Type v) where
  eq : α → β → Result Bool
  ne : α → β → Result Bool := fun x y => do return !(← eq x y)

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
