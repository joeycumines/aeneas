module
public import Aeneas.Bounded.Collections

@[expose] public section
namespace Aeneas.Bounded

def core.slice.Slice.is_empty (xs : Slice α) : Result Bool := .ok xs.val.isEmpty

unsafe def Layout.windowProved (xs : List α) (n : Nat) (_ : n = xs.length)
    (_ : n < UScalarTy.Usize.size) : Slice α := window xs n

unsafe def Layout.restProved (ts : Skew.Blocks α) (n : Nat) {live : List α}
    (_ : ts = Skew.build live) (_ : n = live.length) (_ : n < UScalarTy.Usize.size) :
    Slice α := rest ts n

/-- A borrow changes the bounds, not the contents. Querying either length
does not force `take` or the suffix. -/
@[implemented_by Layout.windowProved]
def Slice.window (xs : List α) (n : Nat) (eq : n = xs.length)
    (h : n < UScalarTy.Usize.size) : Slice α :=
  @Slice.mk α xs (eq ▸ h) ⟨_, rfl, n, eq, _, Skew.index_eq xs⟩

@[simp] theorem Slice.window_val (xs : List α) (n eq h) :
    (Slice.window xs n eq h).val = xs := rfl

/-- A borrow that reaches the end of a slice, given by the index of its elements. -/
@[implemented_by Layout.restProved]
def Slice.rest (ts : Skew.Blocks α) (n : Nat) {live : List α} (leads : ts = Skew.build live)
    (eq : n = live.length) (h : n < UScalarTy.Usize.size) : Slice α :=
  @Slice.mk α (Skew.spread ts) (by simpa [leads, ← eq] using h)
    ⟨_, rfl, n, by simp [leads, eq], ts, by simp [leads]⟩

@[simp] theorem Slice.rest_val (ts : Skew.Blocks α) (n : Nat) {live : List α}
    (leads : ts = Skew.build live) (eq h) : (Slice.rest ts n leads eq h).val = live := by
  simp [Slice.rest, leads]

/-- The left part reads its own elements from the index (`Skew.prefix_build`), and the right one
shares those of `xs`. A parser that keeps borrowing pieces of its input copies only the pieces. -/
unsafe def Layout.splitAt (xs : Slice α) (i : Std.Usize) : Result (Slice α × Slice α) :=
  let whole : Owned α := unsafeCast xs
  let n := whole.view.count
  if i.val ≤ n then
    let left : Thunk (List α) := ⟨fun _ => Skew.prefix whole.view.ahead.get i.val⟩
    let right : Thunk (List α) := ⟨fun _ => whole.val.get.drop i.val⟩
    .ok (unsafeCast (Owned.mk left ⟨⟨fun _ => Skew.build left.get.reverse⟩, i.val,
          ⟨fun _ => Skew.build left.get⟩⟩),
         unsafeCast (Owned.mk right ⟨⟨fun _ => Skew.build right.get.reverse⟩, n - i.val,
          ⟨fun _ => Skew.skip whole.view.ahead.get i.val⟩⟩))
  else .fail .arrayOutOfBounds

@[implemented_by Layout.splitAt]
def core.slice.Slice.split_at (xs : Slice α) (i : Std.Usize) : Result (Slice α × Slice α) :=
  if h : i.val ≤ xs.len.val then
    .ok (Slice.window (xs.val.take i.val) i.val (by
            rw [List.length_take, Nat.min_eq_left (xs.len_val ▸ h)]) i.bound,
         Slice.rest (Skew.skip xs.view.ahead i.val) (xs.len.val - i.val) (live := xs.val.drop i.val)
            (by simp) (by simp) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) xs.len.bound))
  else .fail .arrayOutOfBounds

theorem split_at_spec (xs : Slice α) (i : Std.Usize) (h : i.val ≤ xs.val.length) :
    ∃ left right, core.slice.Slice.split_at xs i = .ok (left, right) ∧
      left.val ++ right.val = xs.val ∧ left.val.length = i.val := by
  rw [core.slice.Slice.split_at, dite_eq_left (by simpa using h)]
  refine ⟨_, _, rfl, by simp, ?_⟩
  exact (List.length_take (i := i.val) (l := xs.val)).trans (Nat.min_eq_left h)

theorem split_at_fail (xs : Slice α) (i : Std.Usize) (e : Error) :
    core.slice.Slice.split_at xs i = .fail e ↔
      xs.val.length < i.val ∧ e = .arrayOutOfBounds := by
  unfold core.slice.Slice.split_at
  split
  · rename_i h
    simp only [Slice.len_val] at h
    simp [Nat.not_lt_of_ge h]
  · rename_i h
    simp only [Slice.len_val] at h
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
