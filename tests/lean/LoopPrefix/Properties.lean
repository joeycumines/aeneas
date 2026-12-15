module
public import LoopPrefix.LoopPrefix

public section
set_option maxRecDepth 4096
open Aeneas.Bounded
open Aeneas.Bounded.core.slice.iter Aeneas.Bounded.alloc.vec
namespace loop_prefix

private theorem len_eq_limit (out : Vec α) (limit : Std.Usize) :
    Vec.len out = limit ↔ out.val.length = limit.val := by
  cases limit
  constructor
  · exact congrArg UScalar.val
  · intro h
    cases h
    rfl

private theorem push_eq (out : Vec α) (x : α) (h : out.val.length + 1 < UScalarTy.Usize.size) :
    Vec.push out x = .ok ⟨out.val ++ [x], by simpa using h⟩ := by
  rw [Vec.push, dite_eq_left h]

private theorem clone_bytes (v : Vec Std.U8) :
    CloneVec.clone core.clone.CloneU8 v = .ok v := by
  have elements (xs : List Std.U8) : cloneElements core.clone.CloneU8 xs = .ok xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have byte : core.clone.CloneU8.clone x = .ok x := rfl
      simp only [cloneElements, byte, bind_ok, ih, pure]
  unfold CloneVec.clone
  split
  · rename_i ys h
    have hValue := Result.ok.inj (h.symm.trans (elements v.val))
    subst ys
    cases v
    rfl
  · rename_i h
    rw [elements] at h
    cases h
  · rename_i h
    rw [elements] at h
    cases h

-- The accumulator grows by one in input order, and its length plus the
-- remaining length stays bounded by the original slice's live length.
-- The final next is counted whether it returns None or causes a break.
private theorem prefix_spec (input : Slice α) (limit : Std.Usize)
    (body : Iter α × Vec α → Result (ControlFlow (Iter α × Vec α) (Vec α)))
    (finish : ∀ out, body (⟨[]⟩, out) = .ok (.done out))
    (stop : ∀ x xs out, out.val.length = limit.val →
      body (⟨x :: xs⟩, out) = .ok (.done out))
    (step : ∀ x xs out (h : out.val.length + 1 < UScalarTy.Usize.size),
      out.val.length ≠ limit.val →
      body (⟨x :: xs⟩, out) = .ok (.cont (⟨xs⟩, ⟨out.val ++ [x], by simpa using h⟩))) :
    ∃ out, loop body ((⟨input.val⟩ : Iter α), Vec.new α) = .ok out ∧
      out.val = input.val.take limit.val := by
  have runs (remaining : List α) (out : Vec α)
      (hLimit : out.val.length ≤ limit.val)
      (hSize : out.val.length + remaining.length < UScalarTy.Usize.size) :
      ∃ result, Runs body (⟨remaining⟩, out)
        (min (limit.val - out.val.length) remaining.length + 1) (.ok result) ∧
        result.val = out.val ++ remaining.take (limit.val - out.val.length) := by
    induction remaining generalizing out with
    | nil => exact ⟨out, by simpa using Runs.done (finish out), by simp⟩
    | cons x xs ih =>
      by_cases hStop : out.val.length = limit.val
      · exact ⟨out, by simpa [hStop] using Runs.done (stop x xs out hStop), by simp [hStop]⟩
      have hLt := Nat.lt_of_le_of_ne hLimit hStop
      have hNextSize : (out.val.length + 1) + xs.length < UScalarTy.Usize.size := by
        simpa only [List.length_cons, Nat.add_succ, Nat.succ_add] using hSize
      have hPush := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hNextSize
      let next : Vec α := ⟨out.val ++ [x], by simpa using hPush⟩
      have hNext : next.val.length = out.val.length + 1 := by simp [next]
      obtain ⟨result, run, value⟩ := ih next
        (by simpa only [hNext] using Nat.succ_le_of_lt hLt)
        (by simpa only [hNext] using hNextSize)
      have hRemaining : limit.val - out.val.length = (limit.val - next.val.length) + 1 := by
        rw [hNext, Nat.sub_succ]
        exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hLt)).symm
      refine ⟨result, ?_, ?_⟩
      · rw [hRemaining, List.length_cons, Nat.add_min_add_right]
        exact .cont (step x xs out hPush hStop) run
      · rw [value, hRemaining, List.take_succ_cons]
        simp [next, List.append_assoc]
  have hSize : (Vec.new α).val.length + input.val.length < UScalarTy.Usize.size := by
    simpa [Vec.new] using input.bound
  obtain ⟨out, run, value⟩ := runs input.val (Vec.new α) (Nat.zero_le _) hSize
  have hSteps : min (limit.val - (Vec.new α).val.length) input.val.length + 1 ≤
      LoopBound.steps ((⟨input.val⟩ : Iter α), Vec.new α) :=
    Nat.succ_le_succ (Nat.min_le_right ..)
  exact ⟨out, run.iterate_eq hSteps, value⟩

/- These laws use the live-element collection model. They do not prove
   that Rust can allocate the outer buffer (with Vec<u8>-sized slots in
   `cloned`) or the cloned inner byte buffers. Rust's reservations,
   including growth, must fit the target layout and the `isize::MAX`
   byte limit, and the allocator must supply the memory. -/

theorem copied_spec (input : Slice Std.U8) (limit : Std.Usize) :
    ∃ out, copied input limit = .ok out ∧ out.val = input.val.take limit.val := by
  apply prefix_spec input limit (fun (iter, out) => copied_loop.body limit iter out)
  · intro out
    rfl
  · intro x xs out hStop
    simp only [copied_loop.body, IteratorSliceIter.next, bind_ok,
      ite_eq_left ((len_eq_limit out limit).2 hStop)]
  · intro x xs out hPush hStop
    simp only [copied_loop.body, IteratorSliceIter.next, bind_ok,
      ite_eq_right (fun h => hStop ((len_eq_limit out limit).1 h)), push_eq out x hPush]

theorem cloned_spec (input : Slice (Vec Std.U8)) (limit : Std.Usize) :
    ∃ out, cloned input limit = .ok out ∧ out.val = input.val.take limit.val := by
  apply prefix_spec input limit (fun (iter, out) => cloned_loop.body limit iter out)
  · intro out
    rfl
  · intro x xs out hStop
    simp only [cloned_loop.body, IteratorSliceIter.next, bind_ok,
      ite_eq_left ((len_eq_limit out limit).2 hStop)]
  · intro x xs out hPush hStop
    simp only [cloned_loop.body, IteratorSliceIter.next, bind_ok,
      ite_eq_right (fun h => hStop ((len_eq_limit out limit).1 h)), clone_bytes, push_eq out x hPush]

-- Compare full constructor results, independently of the universal laws.
private def b11 : Std.U8 := ⟨11, by decide⟩
private def b12 : Std.U8 := ⟨12, by decide⟩
private def b13 : Std.U8 := ⟨13, by decide⟩
private def bytes : Slice Std.U8 := ⟨[b12, b13], by decide⟩
private def vectors : Slice (Vec Std.U8) := ⟨[⟨[b11], by decide⟩, bytes], by decide⟩

private theorem copied_empty : copied ⟨[], by decide⟩ ⟨1, by decide⟩ = .ok ⟨[], by decide⟩ := rfl
private theorem copied_zero : copied bytes ⟨0, by decide⟩ = .ok ⟨[], by decide⟩ := rfl
private theorem copied_break : copied bytes ⟨1, by decide⟩ = .ok ⟨[b12], by decide⟩ := rfl
private theorem copied_exact : copied bytes ⟨2, by decide⟩ = .ok ⟨[b12, b13], by decide⟩ := rfl
private theorem copied_past_end : copied bytes ⟨2 ^ 64 - 1, by decide⟩ =
    .ok ⟨[b12, b13], by decide⟩ := rfl

private theorem cloned_empty : cloned ⟨[], by decide⟩ ⟨1, by decide⟩ = .ok ⟨[], by decide⟩ := rfl
private theorem cloned_zero : cloned vectors ⟨0, by decide⟩ = .ok ⟨[], by decide⟩ := rfl
private theorem cloned_break : cloned vectors ⟨1, by decide⟩ =
    .ok ⟨[⟨[b11], by decide⟩], by decide⟩ := rfl
private theorem cloned_exact : cloned vectors ⟨2, by decide⟩ =
    .ok ⟨[⟨[b11], by decide⟩, ⟨[b12, b13], by decide⟩], by decide⟩ := rfl
private theorem cloned_past_end : cloned vectors ⟨3, by decide⟩ =
    .ok ⟨[⟨[b11], by decide⟩, ⟨[b12, b13], by decide⟩], by decide⟩ := rfl

#print axioms copied_spec
#print axioms cloned_spec
#print axioms copied_empty
#print axioms copied_zero
#print axioms copied_break
#print axioms copied_exact
#print axioms copied_past_end
#print axioms cloned_empty
#print axioms cloned_zero
#print axioms cloned_break
#print axioms cloned_exact
#print axioms cloned_past_end

end loop_prefix
