module
public import LoopExits.LoopExits
public import Aeneas.Bounded.ScalarLaws

@[expose] public section
open Aeneas.Bounded

namespace loop_exits

def zeroByte : Std.U8 := ⟨0, by decide⟩

def NoMatch (p : Std.U8 → Prop) (xs : List Std.U8) : Prop :=
  ∀ x ∈ xs, ¬ p x

def FirstMatch (p : Std.U8 → Prop) (xs before : List Std.U8) (v : Std.U8) : Prop :=
  NoMatch p before ∧ p v ∧ ∃ after, xs = before ++ v :: after

private theorem no_match_cons {p : Std.U8 → Prop} {x : Std.U8} {xs : List Std.U8}
    (hx : ¬ p x) (hxs : NoMatch p xs) : NoMatch p (x :: xs) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact hx
  · exact hxs v hv

private theorem first_or_none (p : Std.U8 → Prop) [DecidablePred p] (xs : List Std.U8) :
    (∃ before v, FirstMatch p xs before v) ∨ NoMatch p xs := by
  induction xs with
  | nil => exact Or.inr (by simp [NoMatch])
  | cons x xs ih =>
    by_cases hx : p x
    · exact Or.inl ⟨[], x, by simp [NoMatch], hx, xs, rfl⟩
    · rcases ih with ⟨before, v, hbefore, hv, after, rfl⟩ | hnone
      · exact Or.inl ⟨x :: before, v, no_match_cons hx hbefore, hv, after, rfl⟩
      · exact Or.inr (no_match_cons hx hnone)

abbrev byteSum (xs : List Std.U8) : Nat := (xs.map UScalar.val).sum

abbrev RustSum := core.result.Result Std.U8 Std.U8

/-- `finish` distinguishes the Rust result constructors; only arithmetic overflow is
    a bounded-backend failure. The natural-number total does not wrap. -/
def SumResult (total : Nat) (finish : Std.U8 → RustSum) (result : Result RustSum) : Prop :=
  (∃ value, value.val = total ∧ result = .ok (finish value)) ∨
    (256 ≤ total ∧ result = .fail .integerOverflow)

def CheckedSumSpec (run : Bool) (xs : List Std.U8) (extra : Std.U8)
    (result : Result RustSum) : Prop :=
  match run with
  | false => result = .ok (.Ok extra)
  | true =>
    (∃ before, FirstMatch (· = zeroByte) xs before zeroByte ∧
      SumResult (byteSum before) .Err result) ∨
    (NoMatch (· = zeroByte) xs ∧ SumResult (byteSum xs + extra.val) .Ok result)

def FallbackResult (fallback : Std.U8) (result : Result (Option Std.U8)) : Prop :=
  (fallback = zeroByte ∧ result = .ok none) ∨
    (fallback ≠ zeroByte ∧ result = .ok (some fallback))

def FirstNonzeroSpec (xs : List Std.U8) (fallback : Std.U8)
    (result : Result (Option Std.U8)) : Prop :=
  (∃ before v, FirstMatch (· ≠ zeroByte) xs before v ∧ result = .ok (some v)) ∨
    (NoMatch (· ≠ zeroByte) xs ∧ FallbackResult fallback result)

private theorem byte_eq {x y : Std.U8} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem sum_result_unique {total finish r s}
    (hr : SumResult total finish r) (hs : SumResult total finish s) : r = s := by
  rcases hr with ⟨x, hx, rfl⟩ | ⟨hx, rfl⟩
  · rcases hs with ⟨y, hy, rfl⟩ | ⟨hy, rfl⟩
    · rw [byte_eq (hx.trans hy.symm)]
    · exact False.elim (Nat.not_le_of_gt x.bound (hx.symm ▸ hy))
  · rcases hs with ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
    · exact False.elim (Nat.not_le_of_gt y.bound (hy.symm ▸ hx))
    · rfl

private theorem add_ok (a b : Std.U8) (h : a.val + b.val < 256) :
    (a + b : Result Std.U8) = .ok ⟨a.val + b.val, h⟩ := by
  change UScalar.checked .U8 _ = _
  exact (UScalar.checked_eq ..).trans (dite_eq_left h)

private theorem add_overflow (a b : Std.U8) (h : 256 ≤ a.val + b.val) :
    (a + b : Result Std.U8) = .fail .integerOverflow := by
  change UScalar.checked .U8 _ = _
  exact (UScalar.checked_eq ..).trans (dite_eq_right (Nat.not_lt.mpr h))

/-- The final `next` counts as a step. This budget is a `Nat`, so the largest
    modeled slice still has room for that step. -/
theorem slice_loop_budget (xs : Slice Std.U8) :
    LoopBound.steps (⟨xs.val⟩ : core.slice.iter.Iter Std.U8) = xs.val.length + 1 ∧
      xs.val.length + 1 ≤ UScalarTy.Usize.size :=
  ⟨rfl, xs.bound⟩

private theorem checked_sum_next_nonzero (extra sum v : Std.U8) (xs : List Std.U8)
    (hv : v ≠ zeroByte) :
    checked_sum_loop.body extra ⟨v :: xs⟩ sum =
      ((sum + v : Result Std.U8) >>= fun next => .ok (.cont (⟨xs⟩, next))) := by
  change (if v = zeroByte then _ else _) = _
  exact ite_eq_right hv

/-- Lifts the single terminal step through a nonzero prefix. If an addition
    overflows in the prefix, the run stops there without taking the terminal step. -/
private theorem checked_sum_prefix_runs (before rest : List Std.U8) (extra sum : Std.U8)
    (hbefore : NoMatch (· = zeroByte) before) (tailAmount : Nat) (finish : Std.U8 → RustSum)
    (terminal : ∀ acc : Std.U8, ∃ result,
      Runs (fun (it, acc) => checked_sum_loop.body extra it acc) (⟨rest⟩, acc) 1 result ∧
        SumResult (acc.val + tailAmount) finish result) :
    ∃ n result,
      Runs (fun (it, acc) => checked_sum_loop.body extra it acc) (⟨before ++ rest⟩, sum) n result ∧
      (if sum.val + byteSum before < 256 then n = before.length + 1 else n ≤ before.length) ∧
      SumResult (sum.val + byteSum before + tailAmount) finish result := by
  induction before generalizing sum with
  | nil =>
    obtain ⟨result, hrun, hresult⟩ := terminal sum
    refine ⟨1, result, hrun, ?_, ?_⟩
    · simp only [byteSum, List.map_nil, List.sum_nil, Nat.add_zero,
        ite_eq_left (show sum.val < 256 from sum.bound)]
      rfl
    · simpa only [byteSum, List.map_nil, List.sum_nil, Nat.add_zero] using hresult
  | cons v before ih =>
    have hv : v ≠ zeroByte := hbefore v (by simp)
    have htail : NoMatch (· = zeroByte) before := fun x hx => hbefore x (by simp [hx])
    have htotal : sum.val + byteSum (v :: before) = sum.val + v.val + byteSum before := by
      simp only [byteSum, List.map_cons, List.sum_cons, Nat.add_assoc]
    by_cases h : sum.val + v.val < 256
    · obtain ⟨n, result, hrun, hcount, hresult⟩ := ih ⟨sum.val + v.val, h⟩ htail
      have hstep : checked_sum_loop.body extra ⟨(v :: before) ++ rest⟩ sum =
          .ok (.cont (⟨before ++ rest⟩, ⟨sum.val + v.val, h⟩)) := by
        rw [List.cons_append, checked_sum_next_nonzero extra sum v _ hv, add_ok _ _ h]
        rfl
      refine ⟨n + 1, result, .cont hstep hrun, ?_, ?_⟩
      · rw [htotal]
        change (if sum.val + v.val + byteSum before < 256 then _ else _) at hcount
        by_cases hfit : sum.val + v.val + byteSum before < 256
        · rw [ite_eq_left hfit] at hcount ⊢
          exact congrArg Nat.succ hcount
        · rw [ite_eq_right hfit] at hcount ⊢
          exact Nat.succ_le_succ hcount
      · rw [htotal]
        exact hresult
    · have hover := Nat.le_of_not_lt h
      have hp : 256 ≤ sum.val + byteSum (v :: before) := by
        rw [htotal]
        exact Nat.le_trans hover (Nat.le_add_right _ _)
      have hstep : checked_sum_loop.body extra ⟨(v :: before) ++ rest⟩ sum =
          .fail .integerOverflow := by
        rw [List.cons_append, checked_sum_next_nonzero extra sum v _ hv, add_overflow _ _ hover]
        rfl
      exact ⟨1, .fail .integerOverflow, .fail hstep,
        by simp [Nat.not_lt.mpr hp], Or.inr ⟨Nat.le_trans hp (Nat.le_add_right _ _), rfl⟩⟩

/-- A first zero ends the run in that step, unless the preceding prefix already
    overflowed. Neither the suffix nor the additional value affects the result. -/
theorem checked_sum_before_zero_runs (before after : List Std.U8) (extra : Std.U8)
    (hbefore : NoMatch (· = zeroByte) before) :
    ∃ n result,
      Runs (fun (it, acc) => checked_sum_loop.body extra it acc)
        (⟨before ++ zeroByte :: after⟩, zeroByte) n result ∧
      (if byteSum before < 256 then n = before.length + 1 else n ≤ before.length) ∧
      SumResult (byteSum before) .Err result := by
  have terminal (acc : Std.U8) : ∃ result,
      Runs (fun (it, acc) => checked_sum_loop.body extra it acc)
        (⟨zeroByte :: after⟩, acc) 1 result ∧ SumResult (acc.val + 0) .Err result := by
    exact ⟨.ok (.Err acc), .done rfl, Or.inl ⟨acc, rfl, rfl⟩⟩
  simpa [zeroByte] using
    checked_sum_prefix_runs before (zeroByte :: after) extra zeroByte hbefore 0 .Err terminal

/-- Without a zero, the final iterator step adds `extra` once, including on an
    empty slice. A prior overflow preempts that step. -/
theorem checked_sum_no_zero_runs (xs : List Std.U8) (extra : Std.U8)
    (hnone : NoMatch (· = zeroByte) xs) :
    ∃ n result,
      Runs (fun (it, acc) => checked_sum_loop.body extra it acc)
        (⟨xs⟩, zeroByte) n result ∧
      (if byteSum xs < 256 then n = xs.length + 1 else n ≤ xs.length) ∧
      SumResult (byteSum xs + extra.val) .Ok result := by
  have terminal (acc : Std.U8) : ∃ result,
      Runs (fun (it, acc) => checked_sum_loop.body extra it acc)
        (⟨[]⟩, acc) 1 result ∧ SumResult (acc.val + extra.val) .Ok result := by
    by_cases h : acc.val + extra.val < 256
    · let total : Std.U8 := ⟨acc.val + extra.val, h⟩
      refine ⟨.ok (.Ok total), .done ?_, Or.inl ⟨total, rfl, rfl⟩⟩
      change ((acc + extra : Result Std.U8) >>= _) = _
      rw [add_ok _ _ h]
      rfl
    · have hover := Nat.le_of_not_lt h
      refine ⟨.fail .integerOverflow, .fail ?_, Or.inr ⟨hover, rfl⟩⟩
      change ((acc + extra : Result Std.U8) >>= _) = _
      rw [add_overflow _ _ hover]
      rfl
  simpa [zeroByte] using
    checked_sum_prefix_runs xs [] extra zeroByte hnone extra.val .Ok terminal

private theorem prefix_steps_le {n length total : Nat}
    (h : if total < 256 then n = length + 1 else n ≤ length) :
    n ≤ length + 1 := by
  split at h
  · exact Nat.le_of_eq h
  · exact Nat.le_trans h (Nat.le_succ _)

private theorem checked_sum_loop_correct {xs : List Std.U8} {extra : Std.U8}
    {n total : Nat} {finish : Std.U8 → RustSum} {r result : Result RustSum}
    (hrun : Runs (fun (it, acc) => checked_sum_loop.body extra it acc) (⟨xs⟩, zeroByte) n r)
    (hbudget : n ≤ xs.length + 1) (hr : SumResult total finish r) :
    checked_sum_loop ⟨xs⟩ extra zeroByte = result ↔ SumResult total finish result := by
  have h := hrun.iterate_eq hbudget
  change checked_sum_loop ⟨xs⟩ extra zeroByte = r at h
  rw [h]
  exact ⟨fun heq => heq ▸ hr, sum_result_unique hr⟩

/-- Exact full result for every modeled slice. In particular, exhaustion and
    backend failures other than checked arithmetic overflow are impossible. -/
theorem checked_sum_spec (run : Bool) (values : Slice Std.U8) (extra : Std.U8)
    (result : Result RustSum) :
    checked_sum run values extra = result ↔ CheckedSumSpec run values.val extra result := by
  cases run with
  | false =>
    have h : checked_sum false values extra = .ok (.Ok extra) := by
      have hadd := add_ok zeroByte extra (by
        rw [show zeroByte.val = 0 from rfl, Nat.zero_add]
        exact extra.bound)
      have hvalue : (zeroByte + extra : Result Std.U8) = .ok extra :=
        hadd.trans (congrArg Result.ok (byte_eq (Nat.zero_add _)))
      change ((zeroByte + extra : Result Std.U8) >>= _) = _
      rw [hvalue]
      rfl
    rw [h]
    exact eq_comm
  | true =>
    change checked_sum_loop ⟨values.val⟩ extra zeroByte = result ↔ _
    have zeroCase (before after : List Std.U8) (heq : values.val = before ++ zeroByte :: after)
        (hbefore : NoMatch (· = zeroByte) before) :
        checked_sum_loop ⟨values.val⟩ extra zeroByte = result ↔
          SumResult (byteSum before) .Err result := by
      obtain ⟨n, r, hrun, hn, hr⟩ := checked_sum_before_zero_runs before after extra hbefore
      rw [heq]
      apply checked_sum_loop_correct hrun _ hr
      refine Nat.le_trans (prefix_steps_le hn) ?_
      rw [List.length_append]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have noZeroCase (hnone : NoMatch (· = zeroByte) values.val) :
        checked_sum_loop ⟨values.val⟩ extra zeroByte = result ↔
          SumResult (byteSum values.val + extra.val) .Ok result := by
      obtain ⟨n, r, hrun, hn, hr⟩ := checked_sum_no_zero_runs values.val extra hnone
      exact checked_sum_loop_correct hrun (prefix_steps_le hn) hr
    constructor
    · intro h
      rcases first_or_none (· = zeroByte) values.val with
        ⟨before, v, hbefore, hv, after, heq⟩ | hnone
      · subst v
        exact Or.inl ⟨before, ⟨hbefore, rfl, after, heq⟩, (zeroCase before after heq hbefore).mp h⟩
      · exact Or.inr ⟨hnone, (noZeroCase hnone).mp h⟩
    · rintro (⟨before, ⟨hbefore, _, after, heq⟩, hr⟩ | ⟨hnone, hr⟩)
      · exact (zeroCase before after heq hbefore).mpr hr
      · exact (noZeroCase hnone).mpr hr

private theorem first_nonzero_next_zero (fallback : Std.U8) (xs : List Std.U8) :
    first_nonzero_loop.body fallback ⟨zeroByte :: xs⟩ = .ok (.cont ⟨xs⟩) := rfl

/-- After the first nonzero byte, the loop performs no further iterator or
    fallback steps. -/
theorem first_nonzero_hit_runs (before after : List Std.U8) (v fallback : Std.U8)
    (hbefore : NoMatch (· ≠ zeroByte) before) (hv : v ≠ zeroByte) :
    Runs (first_nonzero_loop.body fallback) ⟨before ++ v :: after⟩ (before.length + 1)
      (.ok (some v)) := by
  induction before with
  | nil =>
    apply Runs.done
    simpa [first_nonzero_loop.body, core.slice.iter.IteratorSliceIter.next, zeroByte] using hv
  | cons x before ih =>
    have hx : x = zeroByte := by simpa using hbefore x (by simp)
    have htail : NoMatch (· ≠ zeroByte) before := fun y hy => hbefore y (by simp [hy])
    subst x
    exact .cont (first_nonzero_next_zero fallback _) (ih htail)

/-- Only the step that sees the end of the iterator can return the fallback. -/
theorem first_nonzero_miss_runs (xs : List Std.U8) (fallback : Std.U8)
    (hnone : NoMatch (· ≠ zeroByte) xs) {result : Result (Option Std.U8)}
    (hfallback : FallbackResult fallback result) :
    Runs (first_nonzero_loop.body fallback) ⟨xs⟩ (xs.length + 1) result := by
  induction xs with
  | nil =>
    rcases hfallback with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · apply Runs.done
      change (if fallback = zeroByte then _ else _) = _
      exact ite_eq_left h
    · apply Runs.done
      change (if fallback = zeroByte then _ else _) = _
      exact ite_eq_right h
  | cons x xs ih =>
    have hx : x = zeroByte := by simpa using hnone x (by simp)
    have htail : NoMatch (· ≠ zeroByte) xs := fun y hy => hnone y (by simp [hy])
    subst x
    exact .cont (first_nonzero_next_zero fallback _) (ih htail)

private theorem fallback_result_exists (fallback : Std.U8) :
    ∃ result, FallbackResult fallback result := by
  by_cases h : fallback = zeroByte
  · exact ⟨.ok none, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨.ok (some fallback), Or.inr ⟨h, rfl⟩⟩

private theorem first_nonzero_loop_spec (xs : List Std.U8) (fallback : Std.U8)
    (result : Result (Option Std.U8)) :
    first_nonzero_loop ⟨xs⟩ fallback = result ↔ FirstNonzeroSpec xs fallback result := by
  have hit (before after : List Std.U8) (v : Std.U8) (heq : xs = before ++ v :: after)
      (hbefore : NoMatch (· ≠ zeroByte) before) (hv : v ≠ zeroByte) :
      first_nonzero_loop ⟨xs⟩ fallback = .ok (some v) := by
    rw [heq]
    apply (first_nonzero_hit_runs before after v fallback hbefore hv).iterate_eq
    change before.length + 1 ≤ (before ++ v :: after).length + 1
    rw [List.length_append]
    exact Nat.succ_le_succ (Nat.le_add_right _ _)
  have miss (hnone : NoMatch (· ≠ zeroByte) xs) {r} (hfallback : FallbackResult fallback r) :
      first_nonzero_loop ⟨xs⟩ fallback = r :=
    (first_nonzero_miss_runs xs fallback hnone hfallback).iterate_eq (Nat.le_refl _)
  constructor
  · intro h
    rcases first_or_none (· ≠ zeroByte) xs with ⟨before, v, hbefore, hv, after, heq⟩ | hnone
    · exact Or.inl ⟨before, v, ⟨hbefore, hv, after, heq⟩,
        h.symm.trans (hit before after v heq hbefore hv)⟩
    · obtain ⟨r, hfallback⟩ := fallback_result_exists fallback
      exact Or.inr ⟨hnone, (miss hnone hfallback).symm.trans h ▸ hfallback⟩
  · rintro (⟨before, v, ⟨hbefore, hv, after, heq⟩, rfl⟩ | ⟨hnone, hfallback⟩)
    · exact hit before after v heq hbefore hv
    · exact miss hnone hfallback

/-- Exact full result for every optional slice, including no row and any
    zero/nonzero fallback. No bounded failure or exhaustion is permitted. -/
theorem first_nonzero_spec (row : Option (Slice Std.U8)) (fallback : Std.U8)
    (result : Result (Option Std.U8)) :
    first_nonzero row fallback = result ↔
      FirstNonzeroSpec ((row.map Slice.val).getD []) fallback result := by
  cases row with
  | none =>
    obtain ⟨r, hfallback⟩ := fallback_result_exists fallback
    have absent : first_nonzero none fallback = r := by
      change (if fallback = zeroByte then _ else _) = _
      rcases hfallback with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact ite_eq_left h
      · exact ite_eq_right h
    have empty : first_nonzero_loop ⟨[]⟩ fallback = r :=
      (first_nonzero_miss_runs [] fallback (by simp [NoMatch]) hfallback).iterate_eq (Nat.le_refl _)
    rw [absent.trans empty.symm]
    exact first_nonzero_loop_spec [] fallback result
  | some xs =>
    exact first_nonzero_loop_spec xs.val fallback result

-- Full constructor results for the Rust continuation test and overflow neighbors.
example : checked_sum false ⟨[⟨1, by decide⟩, zeroByte], by decide⟩ ⟨3, by decide⟩ =
    .ok (.Ok ⟨3, by decide⟩) := rfl
example : checked_sum false ⟨[⟨255, by decide⟩, ⟨1, by decide⟩], by decide⟩ ⟨255, by decide⟩ =
    .ok (.Ok ⟨255, by decide⟩) := rfl
example : checked_sum true ⟨[], by decide⟩ ⟨3, by decide⟩ = .ok (.Ok ⟨3, by decide⟩) := rfl
example : checked_sum true ⟨[⟨1, by decide⟩, ⟨2, by decide⟩], by decide⟩ ⟨3, by decide⟩ =
    .ok (.Ok ⟨6, by decide⟩) := rfl
theorem checked_sum_skips_continuation :
    checked_sum true ⟨[⟨1, by decide⟩, zeroByte, ⟨2, by decide⟩], by decide⟩ ⟨255, by decide⟩ =
      .ok (.Err ⟨1, by decide⟩) := rfl
theorem checked_sum_continuation_overflows :
    checked_sum true ⟨[⟨1, by decide⟩], by decide⟩ ⟨255, by decide⟩ =
      .fail .integerOverflow := rfl
example : checked_sum true ⟨[⟨1, by decide⟩], by decide⟩ ⟨254, by decide⟩ =
    .ok (.Ok ⟨255, by decide⟩) := rfl
example : checked_sum true ⟨[⟨255, by decide⟩, ⟨1, by decide⟩, zeroByte], by decide⟩ zeroByte =
    .fail .integerOverflow := rfl
example : first_nonzero none ⟨6, by decide⟩ = .ok (some ⟨6, by decide⟩) := rfl
example : first_nonzero (some ⟨[zeroByte], by decide⟩) zeroByte = .ok none := rfl
theorem first_nonzero_skips_fallback :
    first_nonzero (some ⟨[zeroByte, ⟨5, by decide⟩], by decide⟩) ⟨6, by decide⟩ =
      .ok (some ⟨5, by decide⟩) := rfl
example : first_nonzero (some ⟨[zeroByte, ⟨5, by decide⟩, ⟨7, by decide⟩], by decide⟩) zeroByte =
    .ok (some ⟨5, by decide⟩) := rfl

end loop_exits

#print axioms loop_exits.checked_sum
#print axioms loop_exits.first_nonzero
#print axioms loop_exits.slice_loop_budget
#print axioms loop_exits.checked_sum_before_zero_runs
#print axioms loop_exits.checked_sum_no_zero_runs
#print axioms loop_exits.first_nonzero_hit_runs
#print axioms loop_exits.first_nonzero_miss_runs
#print axioms loop_exits.checked_sum_spec
#print axioms loop_exits.first_nonzero_spec
#print axioms loop_exits.checked_sum_skips_continuation
#print axioms loop_exits.checked_sum_continuation_overflows
#print axioms loop_exits.first_nonzero_skips_fallback
