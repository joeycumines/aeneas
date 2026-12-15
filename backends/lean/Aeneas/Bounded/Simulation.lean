module
public import Aeneas.Bounded.Result
public import Aeneas.Std.Primitives
import all Init.Internal.Order.Basic

/-!
Finite outcomes of the bounded backend agree with the ordinary Aeneas result monad.
The reference uses interaction trees; the bounded computation only uses the definitions
in `Aeneas.Bounded.Result`. Exhaustion has no corresponding reference result.
-/

@[expose] public section
namespace Aeneas.Bounded

def Error.toStd : Error → Std.Error
  | .assertionFailure => .assertionFailure
  | .integerOverflow => .integerOverflow
  | .divisionByZero => .divisionByZero
  | .arrayOutOfBounds => .arrayOutOfBounds
  | .maximumSizeExceeded => .maximumSizeExceeded
  | .panic => .panic
  | .undef => .undef

@[simp] theorem Error.toStd_inj {e f : Error} : e.toStd = f.toStd ↔ e = f := by
  cases e <;> cases f <;> simp [Error.toStd]

/-- `value` translates the whole successful payload, including any returned state
    or backward update. A Rust `Err` carried in a successful payload stays there. -/
def Corresponds (value : α → β) (r : Result α) (ordinary : Std.Result β) : Prop :=
  match r with
  | .ok x => ordinary = .ok (value x)
  | .fail e => ordinary = .fail e.toStd
  | .exhausted => False

theorem corresponds_ok_iff {value : α → β} {r : Result α} {y : β} :
    Corresponds value r (.ok y) ↔ ∃ x, r = .ok x ∧ y = value x := by
  cases r <;> simp [Corresponds]

theorem corresponds_fail_iff {value : α → β} {r : Result α} {e : Std.Error} :
    Corresponds value r (.fail e) ↔ ∃ f, r = .fail f ∧ e = f.toStd := by
  cases r <;> simp [Corresponds]

theorem Corresponds.right_unique {value : α → β} {r : Result α} {s t}
    (hs : Corresponds value r s) (ht : Corresponds value r t) : s = t := by
  cases r
  · exact hs.trans ht.symm
  · exact hs.trans ht.symm
  · exact hs.elim

theorem Corresponds.not_exhausted {value : α → β} {r : Result α} {s}
    (h : Corresponds value r s) : r ≠ .exhausted := by
  rintro rfl
  exact h

theorem Corresponds.not_div {value : α → β} {r : Result α} {s}
    (h : Corresponds value r s) : s ≠ .div := by
  cases r
  · exact fun hdiv => Std.ok_not_div (h.symm.trans hdiv)
  · exact fun hdiv => Std.fail_not_div (h.symm.trans hdiv)
  · exact h.elim

/-- A failed first computation skips the continuation. On success the continuation
    receives the corresponding payload (and thus the updated state, if any). -/
theorem Corresponds.bind {value : α → β} {output : γ → δ}
    {r : Result α} {s : Std.Result β} {k : α → Result γ} {l : β → Std.Result δ}
    (first : Corresponds value r s)
    (next : ∀ x, r = .ok x → Corresponds output (k x) (l (value x))) :
    Corresponds output (bind r k) (Std.bind s l) := by
  cases r
  · rename_i x
    have hs : s = .ok (value x) := first
    rw [hs, Std.bind_ok]
    exact next x rfl
  · rename_i e
    have hs : s = .fail e.toStd := first
    rw [hs, Std.bind_fail]
    rfl
  · exact first.elim

/-- Conditional step simulations compose whenever the entire bind finishes. -/
theorem bind_simulates {value : α → β} {output : γ → δ}
    {r : Result α} {s : Std.Result β} {k : α → Result γ} {l : β → Std.Result δ}
    (first : r ≠ .exhausted → Corresponds value r s)
    (next : ∀ x, k x ≠ .exhausted → Corresponds output (k x) (l (value x)))
    (finished : bind r k ≠ .exhausted) :
    Corresponds output (bind r k) (Std.bind s l) := by
  refine (first ?_).bind ?_
  · rintro rfl
    exact finished rfl
  · intro x hx
    rw [hx] at finished
    exact next x finished

/-- The error is taken from the first computation if it fails. A failure of the
    continuation counts only after the first computation delivers its argument. -/
theorem Corresponds.bind_fail_iff {value : α → β} {output : γ → δ}
    {r : Result α} {s : Std.Result β} {k : α → Result γ} {l : β → Std.Result δ} {e : Error}
    (first : Corresponds value r s)
    (next : ∀ x, r = .ok x → Corresponds output (k x) (l (value x))) :
    Std.bind s l = .fail e.toStd ↔
      r = .fail e ∨ ∃ x, r = .ok x ∧ k x = .fail e := by
  have sim := first.bind next
  suffices Std.bind s l = .fail e.toStd ↔ Bounded.bind r k = .fail e by
    rw [this]
    cases r <;> simp [Bounded.bind]
  constructor
  · intro h
    rw [h] at sim
    obtain ⟨f, hf, he⟩ := corresponds_fail_iff.mp sim
    rw [hf, Error.toStd_inj.mp he]
  · intro h
    rw [h] at sim
    exact sim

def ControlFlow.toStd : ControlFlow α β → Std.ControlFlow α β
  | .cont x => .cont x
  | .done y => .done y

/-- A finite execution of the ordinary loop counts the last body invocation too,
    even when it fails. -/
inductive StdRuns (body : α → Std.Result (Std.ControlFlow α β)) :
    α → Nat → Std.Result β → Prop
  | done (h : body x = .ok (.done y)) : StdRuns body x 1 (.ok y)
  | fail (h : body x = .fail e) : StdRuns body x 1 (.fail e)
  | cont (h : body x = .ok (.cont x')) (rest : StdRuns body x' n r) :
    StdRuns body x (n + 1) r

theorem StdRuns.loop_eq {body : α → Std.Result (Std.ControlFlow α β)} {x n r}
    (run : StdRuns body x n r) : Std.loop body x = r := by
  induction run with
  | done hs => rw [Std.loop.eq_1, hs, Std.bind_ok]
  | fail hs => rw [Std.loop.eq_1, hs, Std.bind_fail]
  | cont hs _ ih => rw [Std.loop.eq_1, hs, Std.bind_ok]; exact ih

theorem StdRuns.not_div {body : α → Std.Result (Std.ControlFlow α β)} {x n r}
    (run : StdRuns body x n r) : r ≠ .div := by
  induction run with
  | done => exact Std.ok_not_div
  | fail => exact Std.fail_not_div
  | cont _ _ ih => exact ih

section Reference
open Lean.Order Aeneas.Data.Coinductive
unseal Std.Result

private theorem stdResult_cases (r : Std.Result α) :
    (∃ y, r = .ok y) ∨ (∃ e, r = .fail e) ∨ r = .div := by
  cases r using Std.Result.cases
  · exact Or.inl ⟨_, rfl⟩
  · rename_i eff k
    cases eff
    rename_i e
    refine Or.inr (Or.inl ⟨e, ?_⟩)
    rw [Std.Result.fail_eq_vis]
    exact congrArg (Std.Result.vis (.fail e)) (funext fun a => a.elim)
  · exact Or.inr (Or.inr rfl)

/-- The reference effect has no responses. Every non-divergent chain supremum
    already occurs in its chain, including a failure with its original error. -/
private theorem stdResult_csup_mem {c : Std.Result α → Prop} (hc : chain c)
    (hdiv : CCPO.csup hc ≠ .div) : c (CCPO.csup hc) := by
  obtain ⟨y, h⟩ | ⟨e, h⟩ | h := stdResult_cases (CCPO.csup hc)
  · rw [h]
    exact ITree.csup_ret_mem hc h
  · rw [h]
    obtain ⟨k, hk⟩ := ITree.csup_vis_mem hc (h.trans (Std.Result.fail_eq_vis e))
    have he : Std.Result.vis (.fail e) k = Std.Result.fail e :=
      congrArg (Std.Result.vis (.fail e)) (funext fun a => a.elim)
    rw [← he]
    exact hk
  · exact (hdiv h).elim

/-- The ordinary least fixed point can return or fail only after a finite run. -/
theorem StdRuns.of_loop {body : α → Std.Result (Std.ControlFlow α β)} {x}
    (h : Std.loop body x ≠ .div) : ∃ n, StdRuns body x n (Std.loop body x) := by
  refine Std.loop.fixpoint_induct body
    (fun f => ∀ x, f x ≠ .div → ∃ n, StdRuns body x n (f x)) ?_ ?_ x h
  · refine admissible_pi _ (fun x => admissible_apply
      (fun x r => r ≠ .div → ∃ n, StdRuns body x n r) x ?_)
    intro c hc ih hdiv
    exact ih _ (stdResult_csup_mem hc hdiv) hdiv
  · intro f ih x
    dsimp only
    obtain ⟨flow, hstep⟩ | ⟨e, hstep⟩ | hstep := stdResult_cases (body x)
    · rw [hstep, Std.bind_ok]
      cases flow
      · rename_i x'
        intro hdiv
        obtain ⟨n, rest⟩ := ih x' hdiv
        exact ⟨n + 1, .cont hstep rest⟩
      · exact fun _ => ⟨1, .done hstep⟩
    · rw [hstep, Std.bind_fail]
      exact fun _ => ⟨1, .fail hstep⟩
    · rw [hstep, Std.bind_div]
      exact fun hdiv => (hdiv rfl).elim

end Reference

theorem stdRuns_iff_loop_eq {body : α → Std.Result (Std.ControlFlow α β)} {x r} :
    (∃ n, StdRuns body x n r) ↔ Std.loop body x = r ∧ r ≠ .div := by
  constructor
  · rintro ⟨_, run⟩
    exact ⟨run.loop_eq, run.not_div⟩
  · rintro ⟨rfl, h⟩
    exact StdRuns.of_loop h

section Simulation
variable {body : α → Result (ControlFlow α β)}
variable {ordinary : α → Std.Result (Std.ControlFlow α β)}

theorem Runs.toStdRuns {x n r} (run : Runs body x n r)
    (step : ∀ x, body x ≠ .exhausted → Corresponds ControlFlow.toStd (body x) (ordinary x)) :
    ∃ s, StdRuns ordinary x n s ∧ Corresponds id r s := by
  have agree {x r} (h : body x = r) (hr : r ≠ .exhausted) :
      Corresponds ControlFlow.toStd r (ordinary x) := by
    rw [← h]
    exact step x (h ▸ hr)
  induction run with
  | done h =>
    exact ⟨_, .done (agree h nofun), rfl⟩
  | fail h =>
    exact ⟨_, .fail (agree h nofun), rfl⟩
  | cont h _ ih =>
    obtain ⟨s, rest, hs⟩ := ih
    exact ⟨s, .cont (agree h nofun) rest, hs⟩

theorem iterate_simulates {x bound}
    (step : ∀ x, body x ≠ .exhausted → Corresponds ControlFlow.toStd (body x) (ordinary x))
    (finished : iterate body bound x ≠ .exhausted) :
    Corresponds id (iterate body bound x) (Std.loop ordinary x) := by
  obtain ⟨_, _, run⟩ := iterate_sound rfl finished
  obtain ⟨_, referenceRun, h⟩ := run.toStdRuns step
  rw [referenceRun.loop_eq]
  exact h

theorem StdRuns.toRuns {x n s} (run : StdRuns ordinary x n s)
    (step : ∀ x, ordinary x ≠ .div → Corresponds ControlFlow.toStd (body x) (ordinary x)) :
    ∃ r, Runs body x n r ∧ Corresponds id r s := by
  have agree {x r} (h : ordinary x = r) (hr : r ≠ .div) :
      Corresponds ControlFlow.toStd (body x) r := by
    rw [← h]
    exact step x (h ▸ hr)
  induction run with
  | done h =>
    obtain ⟨flow, hb, hs⟩ := corresponds_ok_iff.mp (agree h Std.ok_not_div)
    cases flow <;> cases hs
    exact ⟨_, .done hb, rfl⟩
  | fail h =>
    obtain ⟨_, hb, hs⟩ := corresponds_fail_iff.mp (agree h Std.fail_not_div)
    exact ⟨_, .fail hb, congrArg (@Std.Result.fail β) hs⟩
  | cont h _ ih =>
    obtain ⟨flow, hb, hs⟩ := corresponds_ok_iff.mp (agree h Std.ok_not_div)
    cases flow <;> cases hs
    obtain ⟨r, rest, hr⟩ := ih
    exact ⟨r, .cont hb rest, hr⟩

/-- The bound is sufficient exactly when it covers a finite reference run.
    The reverse direction also needs the bounded body to finish each reference step. -/
theorem iterate_corresponds_iff {x bound s}
    (sound : ∀ x, body x ≠ .exhausted → Corresponds ControlFlow.toStd (body x) (ordinary x))
    (complete : ∀ x, ordinary x ≠ .div → body x ≠ .exhausted) :
    Corresponds id (iterate body bound x) s ↔ ∃ n, n ≤ bound ∧ StdRuns ordinary x n s := by
  constructor
  · intro h
    obtain ⟨n, hn, run⟩ := iterate_sound rfl h.not_exhausted
    obtain ⟨s', referenceRun, hs'⟩ := run.toStdRuns sound
    have he : s' = s := hs'.right_unique h
    exact ⟨n, hn, he ▸ referenceRun⟩
  · rintro ⟨n, hn, run⟩
    obtain ⟨r, boundedRun, hr⟩ := run.toRuns (fun x h => sound x (complete x h))
    rw [boundedRun.iterate_eq hn]
    exact hr

/-- A divergent reference cannot have a finished bounded result at any bound.
    The converse needs both step hypotheses and exhaustion at *every* bound.
    A single exhausted result can also mean the finite run needs more steps. -/
theorem iterate_exhausted_of_loop_div {x bound}
    (sound : ∀ x, body x ≠ .exhausted → Corresponds ControlFlow.toStd (body x) (ordinary x))
    (hdiv : Std.loop ordinary x = .div) :
    iterate body bound x = .exhausted := by
  apply Classical.byContradiction
  intro h
  exact (iterate_simulates sound h).not_div hdiv

theorem loop_div_iff_all_exhausted {x}
    (sound : ∀ x, body x ≠ .exhausted → Corresponds ControlFlow.toStd (body x) (ordinary x))
    (complete : ∀ x, ordinary x ≠ .div → body x ≠ .exhausted) :
    Std.loop ordinary x = .div ↔ ∀ bound, iterate body bound x = .exhausted := by
  refine ⟨fun h _ => iterate_exhausted_of_loop_div sound h, ?_⟩
  intro h
  apply Classical.byContradiction
  intro hdiv
  obtain ⟨n, run⟩ := StdRuns.of_loop hdiv
  exact ((iterate_corresponds_iff sound complete).mpr ⟨n, Nat.le_refl n, run⟩).not_exhausted (h n)

end Simulation
end Aeneas.Bounded
