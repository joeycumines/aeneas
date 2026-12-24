module
import Aeneas.Bounded.Slice
import Aeneas.Bounded.CollectionLaws
import Aeneas.Bounded.SkewLaws

/-! Standalone kernel regression for an append-heavy producer followed by
    sequential reads. Run with lean -s 262144 -M 4096. -/
open Aeneas.Bounded
open alloc.vec

namespace Reduction
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private def build : Nat → Result (Vec Nat)
  | 0 => .ok (Vec.new Nat)
  | n + 1 => do
    let v ← build n
    -- Observe every intermediate length, as when assigning row IDs.
    v.push v.len.val

private def scan (xs : Slice Nat) : Nat → Result Nat
  | 0 => .ok 0
  | n + 1 => do
    let i := UScalar.wrap .Usize n
    let (_, rest) ← core.slice.Slice.split_at xs i
    let x ← xs.index_usize i
    return (← scan xs n) + x + rest.len.val

-- Each summand is i + (512 - i). Reversed order alone
-- is caught by the independent list equality.
theorem ordered : build 512 = .ok ⟨List.range 512, by decide +kernel⟩ := by
  exact Eq.refl (build 512)

theorem scanned : (build 512 >>= fun v => scan v 512) = .ok 262144 := by
  exact Eq.refl (build 512 >>= fun v => scan v 512)

example : (build 3 >>= fun v => v.index_usize ⟨3, by decide⟩) =
    .fail .arrayOutOfBounds := rfl
example : (build 3 >>= fun v => core.slice.Slice.split_at v ⟨4, by decide⟩) =
    .fail .arrayOutOfBounds := rfl

example (xs : Slice Std.U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 xs = .ok xs := by
  exact alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun _ _ => rfl)
-- Force each observation in order, including the final empty vector.
private def drain : Nat → Vec Nat → Result (List (Option Nat) × Vec Nat)
  | 0, v => .ok ([], v)
  | n + 1, v => do
    let (x, rest) ← v.pop
    let (xs, final) ← drain n rest
    return (x :: xs, final)

theorem drained : (build 512 >>= drain 513) =
    .ok (((List.range 512).reverse.map some) ++ [none], Vec.new Nat) := by
  exact Eq.refl (build 512 >>= drain 513)

-- A parser's cursor: read the first element, then borrow what follows it. Each
-- borrow is made from the one before, down to the empty slice at the end.
private def consume : Nat → Slice Nat → Result (List Nat × Slice Nat)
  | 0, xs => .ok ([], xs)
  | n + 1, xs => do
    let x ← xs.index_usize ⟨0, by decide⟩
    let (_, rest) ← core.slice.Slice.split_at xs ⟨1, by decide⟩
    let (seen, last) ← consume n rest
    return (x :: seen, last)

theorem consumed : (build 512 >>= consume 512) = .ok (List.range 512, Vec.new Nat) := by
  exact Eq.refl (build 512 >>= consume 512)

example : (build 512 >>= consume 513) = .fail .arrayOutOfBounds := rfl

-- A growing row arena: immediately update each new row, then edit the
-- first row without rebuilding all its successors. Check the entire arena.
private def rows : Nat → Result (Vec Nat)
  | 0 => .ok (Vec.new Nat)
  | n + 1 => do
    let v ← (← rows n).push 0
    let inst := core.slice.index.SliceIndexUsizeSlice Nat
    let (x, set) ← Vec.index_mut inst v (UScalar.wrap .Usize n)
    let (_, first) ← Vec.index_mut inst (set (x + n)) ⟨0, by decide⟩
    return first (n + 1)

theorem edited : rows 512 = .ok ⟨512 :: (List.range 512).tail, by decide +kernel⟩ := by
  exact Eq.refl (rows 512)

-- A parser's stack: pop the open container, extend it and push it back, so the
-- depth never changes. Each step must cost the same however many went before.
-- The budget holds only while that is so: at this length, a stack that keeps
-- unevaluated tails exceeds it.
private def fill : Nat → Vec (Vec Nat) → Result (Vec (Vec Nat))
  | 0, stack => .ok stack
  | n + 1, stack => do
    let (top, rest) ← stack.pop
    match top with
    | none => .ok rest
    | some items => fill n (← rest.push (← items.push n))

set_option maxHeartbeats 10000 in
theorem filled : (match (Vec.new (Vec Nat)).push (Vec.new Nat) >>= fill 4096 with
    | .ok stack => stack.val.map (·.val) == [(List.range 4096).reverse]
    | _ => false) = true := by
  decide +kernel
end Reduction
