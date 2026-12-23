module

/-!
# A persistent index for the live elements of a Rust vector

Newest element first, as in a skew binary random-access list. A push
combines the first two equal-sized blocks or prepends a singleton. A pop
undoes that operation. Neither operation traverses the old vector. A
point update copies just the spine to the selected block and one branch
of that block. In particular, writing the last slot does not require
materializing a succession of ever longer forward lists.

`build` fixes a *canonical* representation, so checking a whole vector by
kernel conversion still works against independently written list literals.
The laws below establish the operations on `build xs` for every list,
without relying on a caller-supplied balancing hypothesis.
-/
@[expose] public section
namespace Aeneas.Bounded.Skew

inductive Block (α : Type u) where
  | leaf (x : α)
  | node (half : Nat) (x : α) (left right : Block α)
deriving Repr, DecidableEq

def Block.size : Block α → Nat
  | .leaf _ => 1
  | .node k .. => k + k + 1

abbrev Blocks (α : Type u) := List (Block α)

/-- The short cases are spelled out. A catch-all would store its argument as given, so that
a stack popped and pushed at the same depth would grow a chain of unevaluated tails. -/
def push (x : α) : Blocks α → Blocks α
  | [] => [.leaf x]
  | [t] => [.leaf x, t]
  | l :: r :: ts =>
    if l.size = r.size then .node l.size x l r :: ts
    else .leaf x :: l :: r :: ts

def pop : Blocks α → Option α × Blocks α
  | [] => (none, [])
  | .leaf x :: ts => (some x, ts)
  | .node _ x l r :: ts => (some x, l :: r :: ts)

def build : List α → Blocks α
  | [] => []
  | x :: xs => push x (build xs)

def Block.emit : Block α → List α → List α
  | .leaf x, rest => x :: rest
  | .node _ x l r, rest => x :: l.emit (r.emit rest)

def unpack : Blocks α → List α
  | [] => []
  | t :: ts => t.emit (unpack ts)

def Block.get : Block α → Nat → Option α
  | .leaf x, 0 | .node _ x .., 0 => some x
  | .leaf _, _ + 1 => none
  | .node k _ l r, i + 1 => if i < k then l.get i else r.get (i - k)

def get : Blocks α → Nat → Option α
  | [], _ => none
  | t :: ts, i => if i < t.size then t.get i else get ts (i - t.size)

def Block.set : Block α → Nat → α → Block α
  | .leaf _, _, y => .leaf y
  | .node k _ l r, 0, y => .node k y l r
  | .node k x l r, i + 1, y =>
    if i < k then .node k x (l.set i y) r else .node k x l (r.set (i - k) y)

def set : Blocks α → Nat → α → Blocks α
  | [], _, _ => []
  | t :: ts, i, y =>
    if i < t.size then t.set i y :: ts else t :: set ts (i - t.size) y

@[simp] theorem pop_push (x : α) (ts : Blocks α) : pop (push x ts) = (some x, ts) := by
  unfold push
  split <;> first | rfl | split <;> rfl

@[simp] theorem pop_build (xs : List α) : pop (build xs) = (xs.head?, build xs.tail) := by
  cases xs <;> simp [build] <;> rfl

@[simp] theorem unpack_push (x : α) (ts : Blocks α) : unpack (push x ts) = x :: unpack ts := by
  unfold push
  split <;> first | rfl | split <;> rfl

@[simp] theorem unpack_build (xs : List α) : unpack (build xs) = xs := by
  induction xs <;> simp [build, unpack, *]

theorem build_append (xs ys : List α) :
    build (xs ++ ys) = xs.foldr push (build ys) := by
  induction xs <;> simp [build, *]

@[simp] theorem size_node (k : Nat) (x : α) (l r : Block α) :
    (Block.node k x l r).size = k + k + 1 := rfl

theorem get_push (x : α) (ts : Blocks α) (i : Nat) :
    get (push x ts) i = match i with
      | 0 => some x
      | n + 1 => get ts n := by
  unfold push
  split
  · cases i <;> rfl
  · cases i <;> rfl
  · rename_i l r tail
    split
    · rename_i eq
      cases i with
      | zero => rfl
      | succ n =>
        simp only [get, size_node, Block.get, eq, Nat.succ_lt_succ_iff]
        by_cases a : n < r.size
        · simp [a, show n < r.size + r.size by omega]
        · simp only [a, ↓reduceIte]
          split <;> split <;> first | rfl | omega | congr 1 <;> omega
    · cases i <;> rfl

@[simp] theorem get_build (xs : List α) (i : Nat) :
    get (build xs) i = xs[i]? := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [build, get_push, ih]

@[simp] theorem Block.size_set (t : Block α) (i : Nat) (x : α) :
    (t.set i x).size = t.size := by
  cases t <;> cases i <;> first | rfl | rw [Block.set]; split <;> rfl

theorem set_push_zero (x y : α) (ts : Blocks α) :
    set (push x ts) 0 y = push y ts := by
  unfold push
  split <;> first | rfl | split <;> rfl

theorem set_push_succ (x y : α) (ts : Blocks α) (i : Nat) :
    set (push x ts) (i + 1) y = push x (set ts i y) := by
  match ts with
  | [] => rfl
  | [t] =>
    change Block.leaf x :: set [t] i y = _
    simp only [set]
    split <;> rfl
  | l :: r :: tail =>
    by_cases same : l.size = r.size
    · rw [push, ite_eq_left same]
      simp only [set, size_node, Block.set, Nat.succ_lt_succ_iff, same]
      by_cases a : i < r.size
      · simp [a, show i < r.size + r.size by omega, push, same]
      · by_cases b : i - r.size < r.size
        · simp [a, b, show i < r.size + r.size by omega, push, same]
        · simp [a, b, show ¬ i < r.size + r.size by omega, push, same,
            show i - r.size - r.size = i - (r.size + r.size) by omega]
    · rw [push, ite_eq_right same]
      change Block.leaf x :: set (l :: r :: tail) i y = _
      simp only [set]
      split <;> simp [push, same] <;> split <;> simpa

@[simp] theorem set_build (xs : List α) (i : Nat) (x : α) :
    set (build xs) i x = build (xs.set i x) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i <;> simp [build, set_push_zero, set_push_succ, ih]

end Aeneas.Bounded.Skew
