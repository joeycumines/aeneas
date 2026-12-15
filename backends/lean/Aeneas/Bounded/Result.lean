module

/-!
First-order computations for `-lean-bounded`. A bound is a proof obligation,
not a termination assumption. In particular, exhausting it is neither a Rust
panic nor a value (including a Rust `Err`). Iteration only forces the next
step on `cont`.
-/

@[expose] public section
namespace Aeneas.Bounded

inductive Error where
  | assertionFailure
  | integerOverflow
  | divisionByZero
  | arrayOutOfBounds
  | maximumSizeExceeded
  | panic
  | undef
deriving DecidableEq, Repr

inductive Result (α : Type u) where
  | ok (value : α)
  | fail (error : Error)
  | exhausted
deriving DecidableEq, Repr

def bind (r : Result α) (k : α → Result β) : Result β :=
  match r with
  | .ok x => k x
  | .fail e => .fail e
  | .exhausted => .exhausted

instance : Monad Result where
  pure := .ok
  bind := bind

@[simp] theorem bind_ok (x : α) (k : α → Result β) :
    (Result.ok x >>= k) = k x := rfl

@[simp] theorem bind_fail (e : Error) (k : α → Result β) :
    (Result.fail e >>= k) = .fail e := rfl

@[simp] theorem bind_exhausted (k : α → Result β) :
    (Result.exhausted >>= k) = .exhausted := rfl

@[simp] theorem map_ok (f : α → β) (x : α) :
    (f <$> Result.ok x) = .ok (f x) := rfl

@[simp] theorem map_fail (f : α → β) (e : Error) :
    (f <$> Result.fail e) = .fail e := rfl

@[simp] theorem map_exhausted (f : α → β) :
    (f <$> Result.exhausted) = .exhausted := rfl

instance : LawfulMonad Result := LawfulMonad.mk' Result
  (id_map := by intro α x; cases x <;> rfl)
  (pure_bind := by intros; rfl)
  (bind_assoc := by intro α β γ x f g; cases x <;> rfl)

def lift (x : α) : Result α := .ok x

def massert (b : Bool) : Result Unit :=
  if b then .ok () else .fail .assertionFailure

inductive ControlFlow (α : Type u) (β : Type v) where
  | cont (state : α)
  | done (value : β)
deriving DecidableEq, Repr

def iterate (body : α → Result (ControlFlow α β)) : Nat → α → Result β
  | 0, _ => .exhausted
  | n + 1, x =>
    match body x with
    | .ok (.done y) => .ok y
    | .ok (.cont x') => iterate body n x'
    | .fail e => .fail e
    | .exhausted => .exhausted

/-- Finite big-step semantics of the unbounded loop. `n` counts executions
    of the body, including the last test. There is no exhaustion rule. -/
inductive Runs (body : α → Result (ControlFlow α β)) : α → Nat → Result β → Prop
  | done (h : body x = .ok (.done y)) : Runs body x 1 (.ok y)
  | fail (h : body x = .fail e) : Runs body x 1 (.fail e)
  | cont (h : body x = .ok (.cont x')) (rest : Runs body x' n r) :
    Runs body x (n + 1) r

theorem Runs.iterate_eq {body : α → Result (ControlFlow α β)} {x n r}
    (run : Runs body x n r) {k} (hk : n ≤ k) : iterate body k x = r := by
  induction run generalizing k with
  | done h | fail h => cases k <;> simp_all [iterate]
  | cont h _ ih =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
    | succ _ => simp only [iterate, h]; exact ih (Nat.le_of_succ_le_succ hk)

theorem iterate_sound {body : α → Result (ControlFlow α β)} {k x r}
    (h : iterate body k x = r) (hr : r ≠ .exhausted) :
    ∃ n, n ≤ k ∧ Runs body x n r := by
  induction k generalizing x with
  | zero => exact False.elim (hr h.symm)
  | succ k ih =>
    rw [iterate] at h
    split at h
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), h ▸ .done (by assumption)⟩
    · obtain ⟨n, hn, run⟩ := ih h
      exact ⟨n + 1, Nat.succ_le_succ hn, .cont (by assumption) run⟩
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), h ▸ .fail (by assumption)⟩
    · exact False.elim (hr h.symm)

theorem Runs.unique {body : α → Result (ControlFlow α β)} {x n m r s}
    (run : Runs body x n r) (other : Runs body x m s) : r = s :=
  (run.iterate_eq (Nat.le_max_left n m)).symm.trans
    (other.iterate_eq (Nat.le_max_right n m))

end Aeneas.Bounded
