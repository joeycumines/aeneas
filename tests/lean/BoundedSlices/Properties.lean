module
public import BoundedSlices.BoundedSlices
import Aeneas.Bounded.CollectionLaws
import Aeneas.Bounded.ScalarLaws

public section
open Aeneas.Bounded
namespace bounded_slices
set_option maxRecDepth 8192

theorem suffix_refused (xs : Slice Std.U8) (n : Std.Usize) (h : xs.val.length < n.val) :
    suffix xs n = .ok (.Err n) := by
  have ht : take xs n = .ok (.Err n) := by
    unfold take
    rw [ite_eq_left (show n > Slice.len xs by change xs.len.val < n.val; simpa using h)]
  unfold suffix
  rw [ht]
  rfl

example : take (Str.ofBytes [1, 2]).bytes ⟨0, by decide⟩ =
    .ok (.Ok (⟨[], by decide⟩, ⟨[⟨1, by decide⟩, ⟨2, by decide⟩], by decide⟩)) := rfl
example : suffix (Str.ofBytes [1, 2]).bytes ⟨1, by decide⟩ =
    .ok (.Ok ⟨[⟨2, by decide⟩], by decide⟩) := rfl
example : suffix (Str.ofBytes [1, 2]).bytes ⟨2, by decide⟩ =
    .ok (.Ok ⟨[], by decide⟩) := rfl
example : suffix (Str.ofBytes [1, 2]).bytes ⟨3, by decide⟩ =
    .ok (.Err ⟨3, by decide⟩) := rfl
example : lengths (Str.ofBytes [1, 6, 0]).bytes = .ok (.Ok ⟨3, by decide⟩) := rfl
example : lengths (Str.ofBytes [0, 2, 6]).bytes = .ok (.Err ⟨3, by decide⟩) := rfl

private theorem split_at_exact (xs : Slice Std.U8) (n : Std.Usize)
    (fits : n.val ≤ xs.val.length) :
    ∃ left right, core.slice.Slice.split_at xs n = .ok (left, right) ∧
      left.val = xs.val.take n.val ∧ right.val = xs.val.drop n.val := by
  rw [core.slice.Slice.split_at, dite_eq_left (by simpa using fits)]
  exact ⟨_, _, rfl, rfl, suffix_eq_drop _ _⟩

theorem take_split (xs : Slice Std.U8) (n : Std.Usize) (fits : n.val ≤ xs.val.length) :
    ∃ left right, take xs n = .ok (.Ok (left, right)) ∧
      left.val = xs.val.take n.val ∧ right.val = xs.val.drop n.val := by
  obtain ⟨left, right, split, hl, hr⟩ := split_at_exact xs n fits
  refine ⟨left, right, ?_, hl, hr⟩
  unfold take
  rw [ite_eq_right (show ¬ n > xs.len from Nat.not_lt_of_ge (by simpa using fits)), split]
  rfl

theorem take_refused (xs : Slice Std.U8) (n : Std.Usize) (short : xs.val.length < n.val) :
    take xs n = .ok (.Err n) := by
  unfold take
  rw [ite_eq_left (show n > xs.len by change xs.len.val < n.val; simpa using short)]

theorem take_eq_ok_iff {xs : Slice Std.U8} {n : Std.Usize} {left right : Slice Std.U8} :
    take xs n = .ok (.Ok (left, right)) ↔
      n.val ≤ xs.val.length ∧ left.val = xs.val.take n.val ∧ right.val = xs.val.drop n.val := by
  by_cases fits : n.val ≤ xs.val.length
  · obtain ⟨l, r, outcome, hl, hr⟩ := take_split xs n fits
    simp only [outcome, Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq,
      Slice.eq_iff_val_eq, hl, hr, fits, true_and, eq_comm]
  · rw [take_refused xs n (Nat.lt_of_not_ge fits)]
    simp [fits]

theorem take_eq_err_iff {xs : Slice Std.U8} {n e : Std.Usize} :
    take xs n = .ok (.Err e) ↔ xs.val.length < n.val ∧ e = n := by
  by_cases fits : n.val ≤ xs.val.length
  · obtain ⟨_, _, outcome, _, _⟩ := take_split xs n fits
    simp [outcome, Nat.not_lt_of_ge fits]
  · have short := Nat.lt_of_not_ge fits
    simp [take_refused xs n short, short, eq_comm]

/-- The returned vector has the suffix's live bytes in order. -/
theorem suffix_copy (xs : Slice Std.U8) (n : Std.Usize) (fits : n.val ≤ xs.val.length) :
    ∃ rest : alloc.vec.Vec Std.U8, suffix xs n = .ok (.Ok rest) ∧
      rest.val = xs.val.drop n.val := by
  obtain ⟨left, rest, split, _, hr⟩ := take_split xs n fits
  have copied : alloc.slice.Slice.to_vec core.clone.CloneU8 rest = .ok rest :=
    alloc.slice.Slice.to_vec_eq_self_iff.mpr fun _ _ => rfl
  refine ⟨rest, ?_, hr⟩
  unfold suffix
  rw [split]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [copied]
  rfl

theorem suffix_eq_ok_iff {xs : Slice Std.U8} {n : Std.Usize} {out : alloc.vec.Vec Std.U8} :
    suffix xs n = .ok (.Ok out) ↔ n.val ≤ xs.val.length ∧ out.val = xs.val.drop n.val := by
  by_cases fits : n.val ≤ xs.val.length
  · obtain ⟨rest, outcome, hr⟩ := suffix_copy xs n fits
    simp only [outcome, Result.ok.injEq, core.result.Result.Ok.injEq,
      Slice.eq_iff_val_eq, hr, fits, true_and, eq_comm]
  · rw [suffix_refused xs n (Nat.lt_of_not_ge fits)]
    simp [fits]

theorem suffix_eq_err_iff {xs : Slice Std.U8} {n e : Std.Usize} :
    suffix xs n = .ok (.Err e) ↔ xs.val.length < n.val ∧ e = n := by
  by_cases fits : n.val ≤ xs.val.length
  · obtain ⟨_, outcome, _⟩ := suffix_copy xs n fits
    simp [outcome, Nat.not_lt_of_ge fits]
  · have short := Nat.lt_of_not_ge fits
    simp [suffix_refused xs n short, short, eq_comm]

private theorem width_fits (count : Std.U8) : count.val + 1 < UScalarTy.Usize.size := by
  have small : count.val < 256 := count.bound
  exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt small) (by decide)

theorem item_width_cons {xs : Slice Std.U8} {count : Std.U8} {bytes : List Std.U8}
    (head : xs.val = count :: bytes) {w : Std.Usize} (width : w.val = count.val + 1) :
    item_width xs = .ok (if count.val ≤ bytes.length then .Ok w else .Err w) := by
  let zero : Std.Usize := ⟨0, by decide⟩
  let one : Std.Usize := ⟨1, by decide⟩
  have get : xs.index_usize zero = .ok count :=
    Slice.index_usize_eq_ok_iff.mpr ⟨by change 0 < xs.val.length; simp [head],
      by simp [zero, head]⟩
  have cast := UScalar.cast_val_of_bits_le (t := .Usize) count (by decide)
  have add : count.cast .Usize + one = Result.ok w :=
    UScalar.add_eq_ok_iff.mpr (by rw [cast]; exact width)
  unfold item_width
  rw [get]
  change ((count.cast .Usize + one) >>= _) = _
  rw [add, bind_ok]
  by_cases fits : count.val ≤ bytes.length
  · have within : w.val ≤ xs.val.length := by
      rw [width, head, List.length_cons]
      exact Nat.succ_le_succ fits
    obtain ⟨item, _, split, hi, _⟩ := take_split xs w within
    have same : item.len = w := by
      apply UScalar.val_inj
      rw [Slice.len_val, hi, List.length_take, Nat.min_eq_left within]
    rw [split, ite_eq_left fits]
    exact congrArg (fun n => Result.ok (core.result.Result.Ok (ε := Std.Usize) n)) same
  · have short : xs.val.length < w.val := by
      rw [head, width, List.length_cons]
      exact Nat.succ_lt_succ (Nat.lt_of_not_ge fits)
    rw [take_refused xs w short, ite_eq_right fits]
    rfl

theorem item_width_spec {xs : Slice Std.U8} {count : Std.U8} {bytes : List Std.U8}
    (head : xs.val = count :: bytes) :
    ∃ w : Std.Usize, w.val = count.val + 1 ∧
      item_width xs = .ok (if count.val ≤ bytes.length then .Ok w else .Err w) :=
  ⟨⟨count.val + 1, width_fits count⟩, rfl, item_width_cons head rfl⟩

theorem item_width_empty (xs : Slice Std.U8) (empty : xs.val = []) :
    item_width xs = .fail .arrayOutOfBounds := by
  unfold item_width
  rw [Slice.index_usize_eq_fail_iff.mpr
    ⟨by rw [empty]; exact Nat.zero_le _, rfl⟩]
  rfl

/-- Each record has a count byte followed by exactly that many payload bytes.
    The terminal rule accounts for the last body execution: either the empty
    suffix (`none`) or the first truncated record (`some` requested width). -/
inductive Records : List Std.U8 → Option Std.Usize → Nat → Prop
  | finished : Records [] none 1
  | truncated {count : Std.U8} {bytes : List Std.U8} {w : Std.Usize}
      (short : bytes.length < count.val) (width : w.val = count.val + 1) :
      Records (count :: bytes) (some w) 1
  | record {count : Std.U8} {payload rest : List Std.U8} {error : Option Std.Usize} {steps : Nat}
      (size : payload.length = count.val) (tail : Records rest error steps) :
      Records (count :: (payload ++ rest)) error (steps + 1)

theorem Records.steps_le (parse : Records xs error steps) : steps ≤ xs.length + 1 := by
  induction parse with
  | finished => exact Nat.le_refl _
  | truncated _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | @record _ payload rest _ _ _ _ ih =>
    simp only [List.length_cons, List.length_append]
    exact Nat.succ_le_succ
      (Nat.le_trans ih (Nat.succ_le_succ (Nat.le_add_left rest.length payload.length)))

theorem Records.total (xs : List Std.U8) : ∃ error steps, Records xs error steps := by
  induction size : xs.length using Nat.strongRecOn generalizing xs with
  | ind length ih =>
    cases xs with
    | nil => exact ⟨none, 1, .finished⟩
    | cons count bytes =>
      by_cases fits : count.val ≤ bytes.length
      · have less : (bytes.drop count.val).length < length := by
          rw [← size, List.length_cons, List.length_drop]
          exact Nat.lt_succ_of_le (Nat.sub_le _ _)
        obtain ⟨error, steps, tail⟩ := ih _ less _ rfl
        have width : (bytes.take count.val).length = count.val := by
          rw [List.length_take, Nat.min_eq_left fits]
        exact ⟨error, steps + 1, by
          simpa only [List.take_append_drop] using Records.record width tail⟩
      · exact ⟨some ⟨count.val + 1, width_fits count⟩, 1,
          .truncated (Nat.lt_of_not_ge fits) rfl⟩

private theorem Records.truncated_prefix (parse : Records xs error steps)
    (refused : error = some w) :
    ∃ before count bytes prefixSteps, xs = before ++ count :: bytes ∧
      Records before none prefixSteps ∧ bytes.length < count.val ∧ w.val = count.val + 1 := by
  induction parse with
  | finished => cases refused
  | @truncated count bytes _ short width =>
    cases refused
    exact ⟨[], count, bytes, 1, rfl, .finished, short, width⟩
  | @record count payload _ _ _ size _ ih =>
    obtain ⟨before, header, bytes, prefixSteps, tail, valid, short, width⟩ := ih refused
    refine ⟨count :: (payload ++ before), header, bytes, prefixSteps + 1, ?_,
      .record size valid, short, width⟩
    rw [List.cons_append, List.append_assoc, ← tail]

private theorem Records.append_prefix (parsed : Records before stop prefixSteps)
    (complete : stop = none) (tail : Records rest error steps) :
    ∃ n, Records (before ++ rest) error n := by
  induction parsed with
  | finished => exact ⟨steps, tail⟩
  | truncated _ _ => cases complete
  | record size _ ih =>
    obtain ⟨n, more⟩ := ih complete
    exact ⟨n + 1, by simpa only [List.cons_append, List.append_assoc]
      using Records.record size more⟩

/-- A truncation is preceded by whole records. In particular a count byte
    within a payload cannot witness a refusal. -/
theorem Records.first_truncated_iff {xs : List Std.U8} {w : Std.Usize} :
    (∃ steps, Records xs (some w) steps) ↔
      ∃ before count bytes steps, xs = before ++ count :: bytes ∧
        Records before none steps ∧ bytes.length < count.val ∧ w.val = count.val + 1 := by
  constructor
  · rintro ⟨_, parse⟩
    exact parse.truncated_prefix rfl
  · rintro ⟨before, count, bytes, _, rfl, valid, short, width⟩
    exact valid.append_prefix rfl (.truncated short width)

private theorem body_at_end (input : Slice Std.U8) (total : Std.Usize)
    (past : input.val.length ≤ total.val) :
    lengths_loop.body input total = .ok (.done (.Ok total)) := by
  unfold lengths_loop.body
  rw [ite_eq_right (show ¬ total < input.len from Nat.not_lt_of_ge (by simpa using past))]

private theorem body_at_byte {input : Slice Std.U8} {total : Std.Usize}
    {count : Std.U8} {bytes : List Std.U8} {w : Std.Usize}
    (suffix : input.val.drop total.val = count :: bytes) (width : w.val = count.val + 1) :
    lengths_loop.body input total =
      if count.val ≤ bytes.length then
        (total + w) >>= fun next => .ok (.cont next)
      else .ok (.done (.Err w)) := by
  have nonempty := congrArg List.length suffix
  simp only [List.length_drop, List.length_cons] at nonempty
  have before : total.val < input.val.length :=
    Nat.sub_pos_iff_lt.mp (nonempty.symm ▸ Nat.succ_pos bytes.length)
  obtain ⟨_, remaining, split, _, hr⟩ := split_at_exact input total (Nat.le_of_lt before)
  unfold lengths_loop.body
  rw [ite_eq_left (show total < input.len by change total.val < input.len.val; simpa using before),
    split, bind_ok]
  change (item_width remaining >>= _) = _
  rw [item_width_cons (hr.trans suffix) width]
  split <;> rfl

/-- Each grammatical record is one continuation of the generated body.
    The accumulator remains within the input, and its suffix is the
    grammar's remaining bytes. -/
theorem Records.runs {rest : List Std.U8} {error : Option Std.Usize} {steps : Nat}
    (parse : Records rest error steps) {input : Slice Std.U8} {total : Std.Usize}
    (within : total.val ≤ input.val.length) (suffix : input.val.drop total.val = rest) :
    Runs (lengths_loop.body input) total steps
      (.ok (error.elim (.Ok input.len) core.result.Result.Err)) := by
  induction parse generalizing total with
  | finished =>
    have noBytes := congrArg List.length suffix
    simp only [List.length_drop, List.length_nil] at noBytes
    have past : input.val.length ≤ total.val := Nat.sub_eq_zero_iff_le.mp noBytes
    have last : total = input.len :=
      UScalar.val_inj ((Nat.le_antisymm within past).trans input.len_val.symm)
    rw [← last]
    exact .done (body_at_end input total past)
  | truncated short width =>
    exact .done ((body_at_byte suffix width).trans (ite_eq_right (Nat.not_le_of_gt short)))
  | @record count payload rest error steps size _ ih =>
    let w : Std.Usize := ⟨count.val + 1, width_fits count⟩
    have oldRemaining := congrArg List.length suffix
    simp only [List.length_drop, List.length_cons, List.length_append] at oldRemaining
    have widthLe : w.val ≤ input.val.length - total.val := by
      change count.val + 1 ≤ input.val.length - total.val
      rw [oldRemaining, ← size]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have nextFits : total.val + w.val ≤ input.val.length :=
      (Nat.add_sub_of_le within) ▸ (Nat.add_le_add_left widthLe total.val)
    let next : Std.Usize := ⟨total.val + w.val, Nat.lt_of_le_of_lt nextFits input.bound⟩
    have advance : total + w = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    have step : lengths_loop.body input total = .ok (.cont next) := by
      rw [body_at_byte suffix (w := w) rfl,
        ite_eq_left (show count.val ≤ (payload ++ rest).length from by simp [← size]),
        advance, bind_ok]
    have remaining : input.val.drop next.val = rest := by
      change input.val.drop (total.val + (count.val + 1)) = rest
      rw [← List.drop_drop, suffix]
      change (payload ++ rest).drop count.val = rest
      rw [← size, List.drop_left]
    exact .cont step (ih nextFits remaining)

theorem lengths_loop_budget {input : Slice Std.U8} {total : Std.Usize}
    (within : total.val ≤ input.val.length) :
    input.val.length - total.val + 1 ≤ LoopBound.steps total := by
  change input.val.length - total.val + 1 ≤ UScalarTy.Usize.size - total.val
  rw [← Nat.sub_add_comm within]
  exact Nat.sub_le_sub_right (Nat.succ_le_of_lt input.bound) _

theorem Records.lengths_loop_eq {input : Slice Std.U8} {total : Std.Usize}
    (within : total.val ≤ input.val.length)
    (parse : Records (input.val.drop total.val) error steps) :
    lengths_loop input total =
      .ok (error.elim (.Ok input.len) core.result.Result.Err) := by
  have fits : steps ≤ input.val.length - total.val + 1 := by
    simpa only [List.length_drop] using parse.steps_le
  exact (parse.runs within rfl).iterate_eq (Nat.le_trans fits (lengths_loop_budget within))

theorem lengths_loop_past_end (input : Slice Std.U8) (total : Std.Usize)
    (past : input.val.length ≤ total.val) : lengths_loop input total = .ok (.Ok total) := by
  have budget : 1 ≤ LoopBound.steps total := Nat.sub_pos_of_lt total.bound
  exact (Runs.done (body_at_end input total past)).iterate_eq budget

/-- From any starting offset there is a finite run returning a Rust result.
    The bound reserves one execution for the terminal test. -/
theorem lengths_loop_runs (input : Slice Std.U8) (total : Std.Usize) :
    ∃ steps result, steps ≤ input.val.length - total.val + 1 ∧
      Runs (lengths_loop.body input) total steps (.ok result) ∧
      lengths_loop input total = .ok result := by
  by_cases within : total.val ≤ input.val.length
  · obtain ⟨error, steps, parse⟩ := Records.total (input.val.drop total.val)
    exact ⟨steps, _, by simpa only [List.length_drop] using parse.steps_le,
      parse.runs within rfl, parse.lengths_loop_eq within⟩
  · have past : input.val.length ≤ total.val := Nat.le_of_lt (Nat.lt_of_not_ge within)
    exact ⟨1, .Ok total, Nat.succ_le_succ (Nat.zero_le _),
      .done (body_at_end input total past), lengths_loop_past_end input total past⟩

private theorem same_run_count {body : α → Result (ControlFlow α β)} {start n m r s}
    (run : Runs body start n r) (other : Runs body start m s) : n = m := by
  induction run generalizing m s with
  | done step =>
    cases other with
    | done => rfl
    | fail otherStep | cont otherStep _ => rw [step] at otherStep <;> cases otherStep
  | fail step =>
    cases other with
    | fail => rfl
    | done otherStep | cont otherStep _ => rw [step] at otherStep <;> cases otherStep
  | cont step _ ih =>
    cases other with
    | done otherStep | fail otherStep => rw [step] at otherStep <;> cases otherStep
    | cont otherStep rest =>
      have same := ControlFlow.cont.inj (Result.ok.inj (step.symm.trans otherStep))
      cases same
      exact congrArg Nat.succ (ih rest)

theorem lengths_loop_run_bound {input : Slice Std.U8} {total : Std.Usize} {steps r}
    (run : Runs (lengths_loop.body input) total steps r) :
    steps ≤ input.val.length - total.val + 1 ∧ r = lengths_loop input total := by
  obtain ⟨_, _, fits, other, outcome⟩ := lengths_loop_runs input total
  exact ⟨by rw [same_run_count run other]; exact fits, (run.unique other).trans outcome.symm⟩

theorem lengths_loop_spec {input : Slice Std.U8} {total : Std.Usize}
    {result : core.result.Result Std.Usize Std.Usize} (within : total.val ≤ input.val.length) :
    lengths_loop input total = .ok result ↔
      ∃ error steps, Records (input.val.drop total.val) error steps ∧
        result = error.elim (.Ok input.len) core.result.Result.Err := by
  constructor
  · intro outcome
    obtain ⟨error, steps, parse⟩ := Records.total (input.val.drop total.val)
    exact ⟨error, steps, parse, Result.ok.inj (outcome.symm.trans (parse.lengths_loop_eq within))⟩
  · rintro ⟨error, steps, parse, rfl⟩
    exact parse.lengths_loop_eq within

theorem lengths_loop_eq_ok_iff {input : Slice Std.U8} {total out : Std.Usize}
    (within : total.val ≤ input.val.length) :
    lengths_loop input total = .ok (.Ok out) ↔
      out = input.len ∧ ∃ steps, Records (input.val.drop total.val) none steps := by
  rw [lengths_loop_spec within]
  constructor
  · rintro ⟨error, steps, parse, outcome⟩
    cases error with
    | none => exact ⟨core.result.Result.Ok.inj outcome, steps, parse⟩
    | some => cases outcome
  · rintro ⟨rfl, steps, parse⟩
    exact ⟨none, steps, parse, rfl⟩

theorem lengths_loop_eq_err_iff {input : Slice Std.U8} {total w : Std.Usize}
    (within : total.val ≤ input.val.length) :
    lengths_loop input total = .ok (.Err w) ↔
      ∃ before count bytes steps, input.val.drop total.val = before ++ count :: bytes ∧
        Records before none steps ∧ bytes.length < count.val ∧ w.val = count.val + 1 := by
  rw [← Records.first_truncated_iff, lengths_loop_spec within]
  constructor
  · rintro ⟨error, steps, parse, outcome⟩
    cases error with
    | none => cases outcome
    | some =>
      have same := core.result.Result.Err.inj outcome
      cases same
      exact ⟨steps, parse⟩
  · rintro ⟨steps, parse⟩
    exact ⟨some w, steps, parse, rfl⟩

theorem lengths_eq_ok_iff {input : Slice Std.U8} {out : Std.Usize} :
    lengths input = .ok (.Ok out) ↔ out = input.len ∧ ∃ steps, Records input.val none steps :=
  lengths_loop_eq_ok_iff (total := ⟨0, by decide⟩) (Nat.zero_le _)

theorem lengths_eq_err_iff {input : Slice Std.U8} {w : Std.Usize} :
    lengths input = .ok (.Err w) ↔
      ∃ before count bytes steps, input.val = before ++ count :: bytes ∧
        Records before none steps ∧ bytes.length < count.val ∧ w.val = count.val + 1 :=
  lengths_loop_eq_err_iff (total := ⟨0, by decide⟩) (Nat.zero_le _)

theorem lengths_runs (input : Slice Std.U8) :
    ∃ steps result, steps ≤ input.val.length + 1 ∧
      Runs (lengths_loop.body input) ⟨0, by decide⟩ steps (.ok result) ∧
      lengths input = .ok result :=
  lengths_loop_runs input ⟨0, by decide⟩

-- Closed checks compare the generated calls directly with full constructors.
example : take (Str.ofBytes [0]).bytes ⟨2, by decide⟩ = .ok (.Err ⟨2, by decide⟩) := rfl
example : item_width (Str.ofBytes []).bytes = .fail .arrayOutOfBounds := rfl
example : lengths (Str.ofBytes []).bytes = .ok (.Ok ⟨0, by decide⟩) := rfl
example : lengths (Str.ofBytes (255 :: List.replicate 254 0)).bytes =
    .ok (.Err ⟨256, by decide⟩) := rfl
example : lengths (Str.ofBytes (255 :: List.replicate 255 0)).bytes =
    .ok (.Ok ⟨256, by decide⟩) := rfl
example : lengths_loop (Str.ofBytes [255, 0]).bytes ⟨1, by decide⟩ =
    .ok (.Ok ⟨2, by decide⟩) := rfl
example : lengths_loop (Str.ofBytes []).bytes ⟨18446744073709551615, by decide⟩ =
    .ok (.Ok ⟨18446744073709551615, by decide⟩) := rfl

theorem replace_exact (rows : Slice (Slice Std.U8)) (i j : Std.Usize) (value : Std.U8) :
    replace rows i j value =
      if hi : i.val < rows.val.length then
        let row := rows.val[i.val]
        if hj : j.val < row.val.length then
          .ok (row.val[j.val], rows.set i (row.set j value))
        else .fail .arrayOutOfBounds
      else .fail .arrayOutOfBounds := by
  by_cases hi : i.val < rows.val.length
  · rw [dite_eq_left hi, replace, Slice.index_mut_usize_of_lt rows i hi, bind_ok]
    by_cases hj : j.val < rows.val[i.val].val.length
    · simp only [hj, ↓reduceDIte, alloc.vec.Vec.index_mut_usize_eq,
        alloc.vec.Vec.deref_eq, Slice.index_mut_usize_of_lt _ _ hj, bind_ok]
    · have bad : rows.val[i.val].index_mut_usize j = .fail .arrayOutOfBounds :=
        Slice.index_mut_usize_eq_fail_iff.mpr ⟨Nat.le_of_not_gt hj, rfl⟩
      simp [hj, bad]
  · have bad : rows.index_mut_usize i = .fail .arrayOutOfBounds :=
      Slice.index_mut_usize_eq_fail_iff.mpr ⟨Nat.le_of_not_gt hi, rfl⟩
    simp [replace, bad, hi]

example : replace ⟨[(Str.ofBytes []).bytes, (Str.ofBytes [7, 8, 9]).bytes], by decide⟩
    ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩ =
    .ok (⟨8, by decide⟩, ⟨[(Str.ofBytes []).bytes, (Str.ofBytes [7, 5, 9]).bytes], by decide⟩) := rfl
example : replace ⟨[(Str.ofBytes [1]).bytes], by decide⟩
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩ = .fail .arrayOutOfBounds := rfl
example : replace ⟨[(Str.ofBytes [1]).bytes], by decide⟩
    ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩ = .fail .arrayOutOfBounds := rfl

end bounded_slices
