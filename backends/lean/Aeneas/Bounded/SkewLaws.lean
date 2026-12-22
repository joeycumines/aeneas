module
public import Aeneas.Bounded.Skew

/-! Bounds on the actual recursive structures used by `Skew.get` and
`Skew.set`. These are structural work bounds, not a bound in seconds on
the Lean kernel. Both operations follow at most one child at a fork. -/
public section
namespace Aeneas.Bounded.Skew

def Block.height : Block α → Nat
  | .leaf _ => 1
  | .node _ _ l r => max l.height r.height + 1

inductive Perfect : Block α → Prop where
  | leaf (x : α) : Perfect (.leaf x)
  | branch (x : α) (hl : Perfect l) (hr : Perfect r) (same : l.size = r.size) :
      Perfect (.node l.size x l r)

theorem Perfect.power {t : Block α} (h : Perfect t) : t.size + 1 = 2 ^ t.height := by
  induction h with
  | leaf => rfl
  | @branch l r x _ _ same left right =>
    simp only [size_node, Block.height, Nat.pow_succ]
    rw [show l.height = r.height from (Nat.pow_right_inj (by decide : 1 < 2)).mp
      (by omega), Nat.max_self, ← right]
    omega

theorem Perfect.length {t : Block α} (h : Perfect t) (rest : List α) :
    (t.emit rest).length = t.size + rest.length := by
  induction h generalizing rest with
  | leaf => simp [Block.emit, Block.size, Nat.add_comm]
  | branch _ _ _ same left right =>
    simp only [Block.emit, List.length_cons, size_node, left, right]
    omega

/-- The first two heights may coincide; after that the heights increase
strictly. Combining the first two blocks restores this invariant. -/
def Rising : Nat → Blocks α → Prop
  | _, [] => True
  | k, t :: ts => k ≤ t.height ∧ Rising (t.height + 1) ts

def Ordered : Blocks α → Prop
  | [] => True
  | t :: ts => Rising t.height ts

theorem height_pos (t : Block α) : 1 ≤ t.height := by
  cases t <;> simp [Block.height]

theorem build_valid (xs : List α) :
    (∀ t ∈ build xs, Perfect t) ∧ Ordered (build xs) := by
  induction xs with
  | nil => simp [build, Ordered]
  | cons x xs ih =>
    rw [build]
    generalize build xs = ts at *
    obtain ⟨good, ordered⟩ := ih
    match ts with
    | [] => exact ⟨by simp [push, Perfect.leaf], trivial⟩
    | [t] =>
      exact ⟨by simp [push, Perfect.leaf, good t (by simp)], height_pos t, trivial⟩
    | l :: r :: rest =>
      have hl := good l (by simp)
      have hr := good r (by simp)
      obtain ⟨le, tail⟩ := ordered
      rw [push]
      split
      · rename_i eq
        constructor
        · intro t mem
          rcases List.mem_cons.mp mem with rfl | h
          · exact .branch x hl hr eq
          · exact good t (by simp [h])
        · simpa only [Ordered, Block.height, Nat.max_eq_right le] using tail
      · rename_i ne
        have lt : l.height < r.height := Nat.lt_of_le_of_ne le fun h =>
          ne (Nat.succ.inj (hl.power.trans ((congrArg (2 ^ ·) h).trans hr.power.symm)))
        exact ⟨by simp only [List.mem_cons]; rintro _ (rfl | h); exact .leaf x
                  exact good _ (by simpa using h),
          height_pos l, lt, tail⟩

theorem Rising.bound {ts : Blocks α} {k top : Nat} (h : Rising k ts)
    (cap : ∀ t ∈ ts, t.height ≤ top) : ts.length ≤ top + 1 - k := by
  induction ts generalizing k with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨le, next⟩ := h
    have := ih next (fun u hu => cap u (by simp [hu]))
    have := cap t (by simp)
    rw [List.length_cons]
    omega

theorem unpack_contains {ts : Blocks α} (valid : ∀ t ∈ ts, Perfect t)
    {t} (mem : t ∈ ts) : t.size ≤ (unpack ts).length := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    rw [unpack, (valid a List.mem_cons_self).length]
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := ih (fun b hb => valid b (by simp [hb])) mem
      omega

/-- A target `usize` is 64 bits. A block with 64 levels already occupies
all possible slots. Otherwise there are at most 64 strictly increasing
heights in the tail, plus the head. -/
theorem build_bounds (xs : List α) (fits : xs.length < 2 ^ 64) :
    (build xs).length ≤ 65 ∧ ∀ t ∈ build xs, t.height ≤ 64 := by
  obtain ⟨good, ordered⟩ := build_valid xs
  have cap : ∀ t ∈ build xs, t.height ≤ 64 := by
    intro t mem
    have within := unpack_contains good mem
    rw [unpack_build] at within
    have pow : 2 ^ t.height ≤ 2 ^ 64 := by rw [← (good t mem).power]; omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow
  refine ⟨?_, cap⟩
  generalize build xs = ts at *
  cases ts with
  | nil => simp
  | cons t rest =>
    have := Rising.bound (ts := rest) (k := t.height) (top := 64) ordered
      (fun u hu => cap u (by simp [hu]))
    have := height_pos t
    rw [List.length_cons]
    omega

end Aeneas.Bounded.Skew
