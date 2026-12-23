module
public import Bounded.Bounded
public import Aeneas.Bounded.ScalarLaws

public section
set_option maxRecDepth 4096
open Aeneas.Bounded
namespace bounded

theorem widen_spec (flag : Bool) :
    widen flag = (if flag then .ok (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨18446744073709551614, by decide⟩)
      else .ok (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨18446744073709551615, by decide⟩)) := by
  cases flag <;> rfl

example : widen true =
    .ok (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨18446744073709551614, by decide⟩) := rfl

example : widen false =
    .ok (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨18446744073709551615, by decide⟩) := rfl

theorem checked_err (e x : Std.U8) : checked (.Err e) x = .ok (.Err e) := rfl

theorem default_flag_spec (bytes : Option (Slice Std.U8)) (fallback : Bool) :
    default_flag bytes fallback = .ok (fallback && !bytes.any (fun s => s.val.isEmpty)) := by
  cases bytes with
  | none => cases fallback <;> rfl
  | some xs =>
    cases xs with
    | mk xs h => cases xs <;> cases fallback <;> rfl

theorem checked_ok (a b : Std.U8) (h : a.val + b.val < UScalarTy.U8.size) :
    checked (.Ok a) b = .ok (.Ok ⟨a.val + b.val, h⟩) := by
  change (UScalar.checked .U8 (a.val + b.val) >>= _) = _
  rw [UScalar.checked_eq, dite_eq_left h]
  rfl

theorem increment_ok (a b : Std.U8) (h : a.val + b.val < UScalarTy.U8.size) :
    increment a b = .ok (a, ⟨a.val + b.val, h⟩) := by
  change (UScalar.checked .U8 (a.val + b.val) >>= _) = _
  rw [UScalar.checked_eq, dite_eq_left h]
  rfl

theorem overflow (a b : Std.U8) (h : UScalarTy.U8.size ≤ a.val + b.val) :
    checked (.Ok a) b = .fail .integerOverflow ∧
    increment a b = .fail .integerOverflow := by
  have over : (a + b : Result Std.U8) = .fail .integerOverflow := by
    change UScalar.checked .U8 _ = _
    rw [UScalar.checked_eq, dite_eq_right (Nat.not_lt.mpr h)]
  simp [checked, increment, over]

@[expose] def permit : Std.U8 := ⟨1, by decide⟩
@[expose] def forbid : Std.U8 := ⟨2, by decide⟩

theorem combine_loop_spec (xs : List Std.U8) (seen : Bool) :
    combine_loop ⟨xs⟩ seen =
      .ok (decide (forbid ∉ xs ∧ (seen = true ∨ permit ∈ xs))) := by
  induction xs generalizing seen with
  | nil => cases seen <;> rfl
  | cons x xs ih =>
    by_cases h : x = forbid
    · subst x; simp; rfl
    by_cases p : x = permit
    · subst x
      change combine_loop ⟨xs⟩ true = _
      rw [ih]
      simp [Ne.symm h]
    · have step : combine_loop.body ⟨x :: xs⟩ seen = .ok (.cont (⟨xs⟩, seen)) := by
        simp [combine_loop.body, core.slice.iter.IteratorSliceIter.next,
          show x ≠ (⟨2, by decide⟩ : Std.U8) from h,
          show x ≠ (⟨1, by decide⟩ : Std.U8) from p]
      unfold combine_loop loop
      change iterate _ (xs.length + 1 + 1) _ = _
      rw [iterate]
      simp only [step]
      change combine_loop ⟨xs⟩ seen = _
      rw [ih]
      simp [Ne.symm h, Ne.symm p]

theorem combine_spec (flags : Slice Std.U8) :
    combine flags = .ok (decide (forbid ∉ flags.val ∧ permit ∈ flags.val)) := by
  change combine_loop ⟨flags.val⟩ false = _
  rw [combine_loop_spec]
  simp

-- Check full results by definitional equality, independently of the laws.
example : checked (.Ok ⟨2, by decide⟩) ⟨3, by decide⟩ = .ok (.Ok ⟨5, by decide⟩) := rfl
example : checked (.Err ⟨8, by decide⟩) ⟨255, by decide⟩ = .ok (.Err ⟨8, by decide⟩) := rfl
example : checked (.Ok permit) ⟨255, by decide⟩ = .fail .integerOverflow := rfl
example : increment ⟨10, by decide⟩ ⟨12, by decide⟩ =
    .ok (⟨10, by decide⟩, ⟨22, by decide⟩) := rfl
example : combine ⟨[], by decide⟩ = .ok false := rfl
example : combine ⟨[permit, ⟨0, by decide⟩], by decide⟩ = .ok true := rfl
example : combine ⟨[permit, ⟨0, by decide⟩, forbid], by decide⟩ = .ok false := rfl
example : combine ⟨[forbid, ⟨0, by decide⟩, permit], by decide⟩ = .ok false := rfl

end bounded
