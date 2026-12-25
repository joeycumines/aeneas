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

/-! ## Dropping from the front

An index of a list whose first element is the newest one. Dropping elements then leaves the
canonical index of the rest: undoing pushes, but a whole branch at a time. -/

noncomputable def Block.skip (t : Block α) : Nat → Blocks α → Blocks α :=
  Block.rec (fun x i ts => match i with | 0 => .leaf x :: ts | _ + 1 => ts)
    (fun h x l r left right i ts => match i with
      | 0 => .node h x l r :: ts
      | i + 1 => if i < h then left i (r :: ts) else right (Nat.sub i h) ts) t

noncomputable def skip (ts : Blocks α) : Nat → Blocks α :=
  List.rec (fun _ => []) (fun t ts next i =>
    if i < t.size then t.skip i ts else next (Nat.sub i t.size)) ts

theorem skip_cons (t : Block α) (ts : Blocks α) (i : Nat) :
    skip (t :: ts) i = if i < t.size then t.skip i ts else skip ts (i - t.size) := rfl

theorem Block.skip_node (h : Nat) (x : α) (l r : Block α) (i : Nat) (ts : Blocks α) :
    (Block.node h x l r).skip (i + 1) ts = if i < h then l.skip i (r :: ts) else r.skip (i - h) ts :=
  rfl

theorem skip_zero (ts : Blocks α) : skip ts 0 = ts := by
  cases ts with
  | nil => rfl
  | cons t ts => cases t <;> rfl

theorem skip_push (x : α) (ts : Blocks α) (i : Nat) : skip (push x ts) (i + 1) = skip ts i := by
  match ts with
  | [] | [_] => rfl
  | l :: r :: ts =>
    by_cases same : l.size = r.size
    · rw [push, ite_eq_left same]
      simp only [skip_cons, size_node, Block.skip_node, Nat.succ_lt_succ_iff, same]
      by_cases a : i < r.size
      · simp [a, show i < r.size + r.size by omega]
      · by_cases b : i - r.size < r.size
        · simp [a, b, show i < r.size + r.size by omega]
        · simp [a, b, show ¬ i < r.size + r.size by omega,
            show i - (r.size + r.size) = i - r.size - r.size by omega]
    · rw [push, ite_eq_right same]
      rfl

@[simp] theorem skip_build (xs : List α) (i : Nat) : skip (build xs) i = build (xs.drop i) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rw [skip_zero, List.drop_zero]
    | succ i => rw [build, skip_push, ih, List.drop_succ_cons]

def Block.dropped : Block α → Nat → Blocks α → Blocks α
  | .leaf x, 0, ts => .leaf x :: ts
  | .leaf _, _ + 1, ts => ts
  | .node h x l r, 0, ts => .node h x l r :: ts
  | .node h _ l r, i + 1, ts => if i < h then l.dropped i (r :: ts) else r.dropped (i - h) ts

@[csimp] theorem Block.skip_eq_dropped : @Block.skip = @Block.dropped := by
  funext α t i ts
  induction t generalizing i ts with
  | leaf x => cases i <;> rfl
  | node h x l r left right =>
    cases i with
    | zero => rfl
    | succ i => rw [Block.skip_node, left, right, Block.dropped]

def dropped : Blocks α → Nat → Blocks α
  | [], _ => []
  | t :: ts, i => if i < t.size then t.dropped i ts else dropped ts (i - t.size)

@[csimp] theorem skip_eq_dropped : @skip = @dropped := by
  funext α ts i
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih => rw [skip_cons, ih, Block.skip_eq_dropped, dropped]

/-! ## Reading a prefix

Only the elements that are asked for, so that a short borrow deep in a long slice costs what it
shows and not what precedes it or follows it. -/

def Block.prefix : Block α → Nat → List α
  | _, 0 => []
  | .leaf x, _ + 1 => [x]
  | .node h x l r, n + 1 => x :: if n ≤ h then l.prefix n else l.emit (r.prefix (n - h))

def «prefix» : Blocks α → Nat → List α
  | [], _ => []
  | t :: ts, n => if n ≤ t.size then t.prefix n else t.emit («prefix» ts (n - t.size))

/-- Every subtree has the size that its parent records. -/
def Block.Sized : Block α → Prop
  | .leaf _ => True
  | .node h _ l r => l.size = h ∧ r.size = h ∧ l.Sized ∧ r.Sized

theorem Block.emit_eq (t : Block α) (rest : List α) : t.emit rest = t.emit [] ++ rest := by
  induction t generalizing rest with
  | leaf x => rfl
  | node h x l r left right => rw [emit, emit, left, right, left (r.emit [])]; simp

theorem Block.length_emit (t : Block α) (sized : t.Sized) : (t.emit []).length = t.size := by
  induction t with
  | leaf x => rfl
  | node h x l r left right =>
    obtain ⟨hl, hr, sl, sr⟩ := sized
    rw [emit, emit_eq]
    simp [left sl, right sr, hl, hr]

theorem Block.prefix_eq (t : Block α) (n : Nat) (sized : t.Sized) :
    t.prefix n = (t.emit []).take n := by
  induction t generalizing n with
  | leaf x => cases n <;> simp [Block.prefix, emit]
  | node h x l r left right =>
    obtain ⟨hl, hr, sl, sr⟩ := sized
    cases n with
    | zero => rfl
    | succ n =>
      have len := l.length_emit sl
      rw [Block.prefix, emit, List.take_succ_cons, l.emit_eq (r.emit []), List.take_append, len, hl]
      split
      · rename_i le
        rw [left n sl, Nat.sub_eq_zero_of_le le]; simp
      · rename_i gt
        rw [l.emit_eq, right _ sr, List.take_of_length_le (l := l.emit []) (by rw [len, hl]; omega)]

theorem sized_push (x : α) (ts : Blocks α) (sized : ∀ t ∈ ts, t.Sized) :
    ∀ t ∈ push x ts, t.Sized := by
  unfold push
  split
  · simp [Block.Sized]
  · simpa [Block.Sized] using sized
  · rename_i l r tail
    simp only [List.mem_cons, forall_eq_or_imp] at sized
    split
    · rename_i same
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨rfl, same.symm, sized.1, sized.2.1⟩, sized.2.2⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨trivial, sized⟩

theorem sized_build (xs : List α) : ∀ t ∈ build xs, t.Sized := by
  induction xs with
  | nil => simp [build]
  | cons x xs ih => exact sized_push x _ ih

theorem prefix_eq (ts : Blocks α) (n : Nat) (sized : ∀ t ∈ ts, t.Sized) :
    «prefix» ts n = (unpack ts).take n := by
  induction ts generalizing n with
  | nil => simp [«prefix», unpack]
  | cons t ts ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at sized
    have len := t.length_emit sized.1
    rw [«prefix», unpack, t.emit_eq (unpack ts), List.take_append, len]
    split
    · rename_i le
      rw [t.prefix_eq n sized.1, Nat.sub_eq_zero_of_le le]; simp
    · rename_i gt
      rw [t.emit_eq, ih _ sized.2, List.take_of_length_le (l := t.emit []) (by omega)]

theorem prefix_build (xs : List α) (n : Nat) : «prefix» (build xs) n = xs.take n := by
  rw [prefix_eq _ _ (sized_build xs), unpack_build]

/-- Front to back, one element at a time. -/
noncomputable def Block.spread (t : Block α) : List α → List α :=
  Block.rec (fun x rest => x :: rest) (fun _ x _ _ left right rest => x :: left (right rest)) t

noncomputable def spread (ts : Blocks α) : List α := List.rec [] (fun t _ rest => t.spread rest) ts

@[csimp] theorem Block.spread_eq_emit : @Block.spread = @Block.emit := by
  funext α t rest
  induction t generalizing rest with
  | leaf x => rfl
  | node h x l r left right =>
    change x :: l.spread (r.spread rest) = _
    rw [left, right, Block.emit]

@[csimp] theorem spread_eq_unpack : @spread = @unpack := by
  funext α ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.spread (spread ts) = _
    rw [ih, Block.spread_eq_emit, unpack]

@[simp] theorem spread_build (xs : List α) : spread (build xs) = xs := by
  rw [spread_eq_unpack, unpack_build]

noncomputable def reverse (xs : List α) : List α → List α :=
  List.rec (fun rest => rest) (fun x _ next rest => next (x :: rest)) xs

@[csimp] theorem reverse_eq_reverseAux : @reverse = @List.reverseAux := by
  funext α xs rest
  induction xs generalizing rest with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Push each element in turn, evaluating the index before the next. -/
noncomputable def pushAll (xs : List α) : Blocks α → Blocks α :=
  List.rec (fun ts => ts) (fun x _ next ts => match push x ts with
    | [] => next []
    | t :: ts => next (t :: ts)) xs

theorem pushAll_cons (x : α) (xs : List α) (ts : Blocks α) :
    pushAll (x :: xs) ts = pushAll xs (push x ts) := by
  change (match push x ts with | [] => pushAll xs [] | t :: ts => pushAll xs (t :: ts)) = _
  split <;> simp only [*]

def pushEach : List α → Blocks α → Blocks α
  | [], ts => ts
  | x :: xs, ts => pushEach xs (push x ts)

@[csimp] theorem pushAll_eq_pushEach : @pushAll = @pushEach := by
  funext α xs ts
  induction xs generalizing ts with
  | nil => rfl
  | cons x xs ih => rw [pushAll_cons, ih]; rfl

theorem pushAll_build (xs ys : List α) :
    pushAll xs (build ys) = build (xs.reverse ++ ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => rw [pushAll_cons, ← build, ih]; simp

/-- `build`, from the last element to the first. -/
noncomputable def index (xs : List α) : Blocks α := pushAll (reverse xs []) []

@[csimp] theorem index_eq_build : @index = @build := by
  funext α xs
  rw [index, reverse_eq_reverseAux]
  exact (pushAll_build _ []).trans (by simp)

theorem index_eq (xs : List α) : index xs = build xs := by rw [index_eq_build]

end Aeneas.Bounded.Skew
