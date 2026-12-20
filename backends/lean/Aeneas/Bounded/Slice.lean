module
public import Aeneas.Bounded.Collections

@[expose] public section
namespace Aeneas.Bounded

def core.slice.Slice.is_empty (xs : Slice α) : Result Bool := .ok xs.val.isEmpty

def core.slice.Slice.split_at (xs : Slice α) (i : Std.Usize) : Result (Slice α × Slice α) :=
  if i.val ≤ xs.val.length then
    .ok (⟨xs.val.take i.val, by
            rw [List.length_take]
            exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) xs.bound⟩,
         ⟨suffix xs.val i.val, by
            rw [suffix_eq_drop, List.length_drop]
            exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) xs.bound⟩)
  else .fail .arrayOutOfBounds

theorem split_at_spec (xs : Slice α) (i : Std.Usize) (h : i.val ≤ xs.val.length) :
    ∃ left right, core.slice.Slice.split_at xs i = .ok (left, right) ∧
      left.val ++ right.val = xs.val ∧ left.val.length = i.val := by
  rw [core.slice.Slice.split_at, ite_eq_left h]
  refine ⟨_, _, rfl, by simp, ?_⟩
  exact (List.length_take (i := i.val) (l := xs.val)).trans (Nat.min_eq_left h)

theorem split_at_fail (xs : Slice α) (i : Std.Usize) (e : Error) :
    core.slice.Slice.split_at xs i = .fail e ↔
      xs.val.length < i.val ∧ e = .arrayOutOfBounds := by
  unfold core.slice.Slice.split_at
  split
  · rename_i h
    simp [Nat.not_lt_of_ge h]
  · rename_i h
    simp [Nat.lt_of_not_ge h, eq_comm]

-- `?` on a Rust Result has two levels of failure. The residual is an
-- ordinary Rust value; only the conversion implementing `From` can fail.
inductive Never

inductive core.ops.control_flow.ControlFlow (B : Type u) (C : Type v) where
  | Continue (x : C)
  | Break (r : B)

structure core.convert.From (α : Type u) (β : Type v) where
  «from» : β → Result α

def core.convert.FromSame (α : Type u) : core.convert.From α α := ⟨.ok⟩

def core.result.Result.Insts.CoreOpsTry.branch (r : core.result.Result α ε) :
    Aeneas.Bounded.Result (core.ops.control_flow.ControlFlow (core.result.Result Never ε) α) :=
  match r with
  | .Ok x => .ok (.Continue x)
  | .Err e => .ok (.Break (.Err e))

def core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    (α : Type u) (conv : core.convert.From δ ε) (r : core.result.Result Never ε) :
    Aeneas.Bounded.Result (core.result.Result α δ) :=
  match r with
  | .Ok x => nomatch x
  | .Err e => do return .Err (← conv.from e)

end Aeneas.Bounded
