module
public import Aeneas.Bounded.Scalar

/-!
Laws for the primitive integer operators on a 64-bit translation target.
The fallible `+`, `-` and `*` instances model Rust with overflow checks enabled.
The `checked` constructors here check representability of a mathematical value.
-/

public section
namespace Aeneas.Bounded

theorem UScalar.le_max (x : UScalar t) : x ≤ UScalar.max t :=
  Nat.le_sub_one_of_lt x.bound

theorem UScalar.max_succ (t : UScalarTy) : (UScalar.max t).val + 1 = 2 ^ t.bits := by
  cases t <;> decide

@[simp] theorem UScalar.cast_fromBool_val (t : UScalarTy) (b : Bool) :
    (UScalar.cast_fromBool t b).val = if b then 1 else 0 := by cases b <;> rfl

@[simp] theorem IScalar.cast_fromBool_val (t : IScalarTy) (b : Bool) :
    (IScalar.cast_fromBool t b).val = if b then 1 else 0 := by cases b <;> rfl

namespace UScalar

theorem checked_eq (t : UScalarTy) (n : Nat) :
    checked t n = if h : n < t.size then .ok ⟨n,h⟩ else .fail .integerOverflow := by
  cases n with
  | zero => rw [dite_eq_left (by cases t <;> decide)]; rfl
  | succ _ => rfl

theorem val_inj {a b : UScalar t} : a.val = b.val → a = b := by
  cases a
  cases b
  intro h
  cases h
  rfl

theorem checked_eq_ok_iff {n : Nat} {z : UScalar t} :
    checked t n = .ok z ↔ z.val = n := by
  constructor
  · intro h
    rw [checked_eq] at h
    split at h
    · exact congrArg UScalar.val (Result.ok.inj h).symm
    · contradiction
  · rintro rfl
    rw [checked_eq,dite_eq_left z.bound]

theorem checked_eq_fail_iff {n : Nat} {e : Error} :
    checked t n = .fail e ↔ t.size ≤ n ∧ e = .integerOverflow := by
  by_cases h : n < t.size
  · simp [checked_eq, h, Nat.not_le_of_lt h]
  · simp [checked_eq, h, Nat.le_of_not_gt h, eq_comm]

theorem checked_ne_exhausted (t : UScalarTy) (n : Nat) :
    checked t n ≠ .exhausted := by
  rw [checked_eq]
  split <;> simp

theorem add_eq_ok_iff {a b z : UScalar t} :
    a + b = Result.ok z ↔ z.val = a.val + b.val := checked_eq_ok_iff

theorem add_eq_fail_iff {a b : UScalar t} {e : Error} :
    a + b = Result.fail e ↔ t.size ≤ a.val + b.val ∧ e = .integerOverflow :=
  checked_eq_fail_iff

theorem add_of_lt (a b : UScalar t) (h : a.val + b.val < t.size) :
    a + b = Result.ok ⟨a.val + b.val, h⟩ := add_eq_ok_iff.mpr rfl

theorem mul_eq_ok_iff {a b z : UScalar t} :
    a * b = Result.ok z ↔ z.val = a.val * b.val := checked_eq_ok_iff

theorem mul_eq_fail_iff {a b : UScalar t} {e : Error} :
    a * b = Result.fail e ↔ t.size ≤ a.val * b.val ∧ e = .integerOverflow :=
  checked_eq_fail_iff

theorem mul_of_lt (a b : UScalar t) (h : a.val * b.val < t.size) :
    a * b = Result.ok ⟨a.val * b.val, h⟩ := mul_eq_ok_iff.mpr rfl

/-- Unsigned subtraction succeeds exactly for the natural difference, without
    identifying a negative difference with Lean's saturating `Nat.sub`. -/
theorem sub_eq_ok_iff {a b z : UScalar t} :
    a - b = Result.ok z ↔ z.val + b.val = a.val := by
  change (if b.val ≤ a.val then checked t (a.val - b.val) else .fail .integerOverflow) =
    .ok z ↔ _
  by_cases h : b.val ≤ a.val
  · rw [ite_eq_left h, checked_eq_ok_iff]
    exact ⟨fun he => he ▸ Nat.sub_add_cancel h,
      fun he => Nat.add_right_cancel (he.trans (Nat.sub_add_cancel h).symm)⟩
  · simp [h, show z.val + b.val ≠ a.val from by grind]

theorem sub_eq_fail_iff {a b : UScalar t} {e : Error} :
    a - b = Result.fail e ↔ a.val < b.val ∧ e = .integerOverflow := by
  change (if b.val ≤ a.val then checked t (a.val - b.val) else .fail .integerOverflow) =
    .fail e ↔ _
  by_cases h : b.val ≤ a.val
  · have hd := Nat.lt_of_le_of_lt (Nat.sub_le a.val b.val) a.bound
    simp [h, checked_eq_fail_iff, Nat.not_le_of_lt hd, Nat.not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h, eq_comm]

theorem sub_of_le (a b : UScalar t) (h : b.val ≤ a.val) :
    a - b = Result.ok ⟨a.val - b.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bound⟩ :=
  sub_eq_ok_iff.mpr (Nat.sub_add_cancel h)

theorem div_eq_ok_iff {a b z : UScalar t} :
    a / b = Result.ok z ↔ b.val ≠ 0 ∧ z.val = a.val / b.val := by
  change (if b.val = 0 then .fail .divisionByZero else checked t (a.val / b.val)) = .ok z ↔ _
  by_cases h : b.val = 0 <;> simp [h, checked_eq_ok_iff]

theorem div_eq_fail_iff {a b : UScalar t} {e : Error} :
    a / b = Result.fail e ↔ b.val = 0 ∧ e = .divisionByZero := by
  change (if b.val = 0 then .fail .divisionByZero else checked t (a.val / b.val)) = .fail e ↔ _
  by_cases h : b.val = 0
  · simp [h, eq_comm]
  · have hd := Nat.lt_of_le_of_lt (Nat.div_le_self a.val b.val) a.bound
    simp [h, checked_eq_fail_iff, Nat.not_le_of_lt hd]

theorem div_of_ne_zero (a b : UScalar t) (h : b.val ≠ 0) :
    a / b = Result.ok ⟨a.val / b.val, Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.bound⟩ :=
  div_eq_ok_iff.mpr ⟨h, rfl⟩

theorem mod_eq_ok_iff {a b z : UScalar t} :
    a % b = Result.ok z ↔ b.val ≠ 0 ∧ z.val = a.val % b.val := by
  change (if b.val = 0 then .fail .divisionByZero else checked t (a.val % b.val)) = .ok z ↔ _
  by_cases h : b.val = 0 <;> simp [h, checked_eq_ok_iff]

theorem mod_eq_fail_iff {a b : UScalar t} {e : Error} :
    a % b = Result.fail e ↔ b.val = 0 ∧ e = .divisionByZero := by
  change (if b.val = 0 then .fail .divisionByZero else checked t (a.val % b.val)) = .fail e ↔ _
  by_cases h : b.val = 0
  · simp [h, eq_comm]
  · have hm := Nat.lt_of_le_of_lt (Nat.mod_le a.val b.val) a.bound
    simp [h, checked_eq_fail_iff, Nat.not_le_of_lt hm]

theorem mod_of_ne_zero (a b : UScalar t) (h : b.val ≠ 0) :
    a % b = Result.ok ⟨a.val % b.val, Nat.lt_of_le_of_lt (Nat.mod_le ..) a.bound⟩ :=
  mod_eq_ok_iff.mpr ⟨h, rfl⟩

theorem operations_ne_exhausted (a b : UScalar t) :
    a + b ≠ Result.exhausted ∧ a - b ≠ Result.exhausted ∧ a * b ≠ Result.exhausted ∧
    a / b ≠ Result.exhausted ∧ a % b ≠ Result.exhausted := by
  refine ⟨checked_ne_exhausted t (a.val + b.val), ?_,
    checked_ne_exhausted t (a.val * b.val), ?_, ?_⟩
  · change (if b.val ≤ a.val then checked t (a.val - b.val) else .fail .integerOverflow) ≠ _
    split <;> simp [checked_ne_exhausted]
  · change (if b.val = 0 then .fail .divisionByZero else checked t (a.val / b.val)) ≠ _
    split <;> simp [checked_ne_exhausted]
  · change (if b.val = 0 then .fail .divisionByZero else checked t (a.val % b.val)) ≠ _
    split <;> simp [checked_ne_exhausted]

end UScalar

namespace IScalar

theorem val_inj {a b : IScalar t} : a.val = b.val → a = b := by
  cases a
  cases b
  intro h
  cases h
  rfl

theorem checked_eq_ok_iff {n : Int} {z : IScalar t} :
    checked t n = .ok z ↔ z.val = n := by
  constructor
  · intro h
    unfold checked at h
    split at h
    · exact congrArg IScalar.val (Result.ok.inj h).symm
    · contradiction
  · rintro rfl
    exact dite_eq_left z.bound

theorem checked_eq_fail_iff {n : Int} {e : Error} :
    checked t n = .fail e ↔ (n < -t.half ∨ t.half ≤ n) ∧ e = .integerOverflow := by
  have hout : ¬(-t.half ≤ n ∧ n < t.half) ↔ n < -t.half ∨ t.half ≤ n := by grind
  by_cases h : -t.half ≤ n ∧ n < t.half
  · simp [checked, h, show ¬(n < -t.half ∨ t.half ≤ n) from fun he => hout.mpr he h]
  · simp [checked, h, hout.mp h, eq_comm]

theorem checked_ne_exhausted (t : IScalarTy) (n : Int) :
    checked t n ≠ .exhausted := by
  unfold checked
  split <;> simp

theorem add_eq_ok_iff {a b z : IScalar t} :
    a + b = Result.ok z ↔ z.val = a.val + b.val := checked_eq_ok_iff

theorem add_eq_fail_iff {a b : IScalar t} {e : Error} :
    a + b = Result.fail e ↔
      (a.val + b.val < -t.half ∨ t.half ≤ a.val + b.val) ∧ e = .integerOverflow :=
  checked_eq_fail_iff

theorem add_of_in_range (a b : IScalar t) (h : -t.half ≤ a.val + b.val ∧ a.val + b.val < t.half) :
    a + b = Result.ok ⟨a.val + b.val, h⟩ := add_eq_ok_iff.mpr rfl

theorem sub_eq_ok_iff {a b z : IScalar t} :
    a - b = Result.ok z ↔ z.val = a.val - b.val := checked_eq_ok_iff

theorem sub_eq_fail_iff {a b : IScalar t} {e : Error} :
    a - b = Result.fail e ↔
      (a.val - b.val < -t.half ∨ t.half ≤ a.val - b.val) ∧ e = .integerOverflow :=
  checked_eq_fail_iff

theorem sub_of_in_range (a b : IScalar t) (h : -t.half ≤ a.val - b.val ∧ a.val - b.val < t.half) :
    a - b = Result.ok ⟨a.val - b.val, h⟩ := sub_eq_ok_iff.mpr rfl

theorem mul_eq_ok_iff {a b z : IScalar t} :
    a * b = Result.ok z ↔ z.val = a.val * b.val := checked_eq_ok_iff

theorem mul_eq_fail_iff {a b : IScalar t} {e : Error} :
    a * b = Result.fail e ↔
      (a.val * b.val < -t.half ∨ t.half ≤ a.val * b.val) ∧ e = .integerOverflow :=
  checked_eq_fail_iff

theorem mul_of_in_range (a b : IScalar t) (h : -t.half ≤ a.val * b.val ∧ a.val * b.val < t.half) :
    a * b = Result.ok ⟨a.val * b.val, h⟩ := mul_eq_ok_iff.mpr rfl

private theorem natAbs_le (x : IScalar t) : (x.val.natAbs : Int) ≤ t.half := by
  obtain ⟨hl, hu⟩ := x.bound
  by_cases h : 0 ≤ x.val
  · rw [Int.ofNat_natAbs_of_nonneg h]
    exact Int.le_of_lt hu
  · rw [Int.ofNat_natAbs_of_nonpos (by grind)]
    grind

private theorem range_of_natAbs_lt {x n : Int} (h : (x.natAbs : Int) < n) :
    -n ≤ x ∧ x < n := by
  by_cases hx : 0 ≤ x
  · rw [Int.ofNat_natAbs_of_nonneg hx] at h
    grind
  · rw [Int.ofNat_natAbs_of_nonpos (by grind)] at h
    grind

theorem tdiv_in_range (a b : IScalar t) (hnz : b.val ≠ 0)
    (hmin : ¬(a.val = -t.half ∧ b.val = -1)) :
    -t.half ≤ a.val.tdiv b.val ∧ a.val.tdiv b.val < t.half := by
  obtain ⟨haMin, haMax⟩ := a.bound
  by_cases hpos : b.val = 1
  · simpa [hpos] using a.bound
  by_cases hneg : b.val = -1
  · simp [hneg] at hmin
    have h : a.val.tdiv b.val = -a.val := by
      rw [hneg, Int.tdiv_neg, Int.tdiv_one]
    rw [h]
    grind
  have hb : 1 < b.val.natAbs := by
    by_cases h : 0 ≤ b.val
    · have := Int.ofNat_natAbs_of_nonneg h
      grind
    · have := Int.ofNat_natAbs_of_nonpos (show b.val ≤ 0 from by grind)
      grind
  by_cases ha : a.val = 0
  · have ht : 0 < t.half := by cases t <;> decide
    rw [ha, Int.zero_tdiv]
    grind
  apply range_of_natAbs_lt
  rw [Int.natAbs_tdiv]
  have haAbs : 0 < a.val.natAbs := Nat.pos_of_ne_zero (by simpa using ha)
  exact Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.div_lt_self haAbs hb)) (natAbs_le a)

theorem tmod_in_range (a b : IScalar t) (h : b.val ≠ 0) :
    -t.half ≤ a.val.tmod b.val ∧ a.val.tmod b.val < t.half := by
  apply range_of_natAbs_lt
  rw [Int.natAbs_tmod]
  have hb : 0 < b.val.natAbs := Nat.pos_of_ne_zero (by simpa using h)
  exact Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.mod_lt a.val.natAbs hb)) (natAbs_le b)

private theorem divRem_eq_ok_iff {op : Int → Int → Int} {a b z : IScalar t} :
    divRem op a b = .ok z ↔ b.val ≠ 0 ∧ ¬(a.val = -t.half ∧ b.val = -1) ∧
      z.val = op a.val b.val := by
  by_cases h : b.val = 0
  · simp [divRem, h]
  · by_cases hm : a.val = -t.half ∧ b.val = -1
    · simp [divRem, hm]
    · simp [divRem, h, hm, checked_eq_ok_iff]

private theorem divRem_eq_fail_iff {op : Int → Int → Int} {a b : IScalar t} {e : Error}
    (inRange : b.val ≠ 0 → ¬(a.val = -t.half ∧ b.val = -1) →
      -t.half ≤ op a.val b.val ∧ op a.val b.val < t.half) :
    divRem op a b = .fail e ↔
      (b.val = 0 ∧ e = .divisionByZero) ∨
      (a.val = -t.half ∧ b.val = -1 ∧ e = .integerOverflow) := by
  by_cases h : b.val = 0
  · simp [divRem, h, eq_comm]
  · by_cases hm : a.val = -t.half ∧ b.val = -1
    · simp [divRem, hm.1, hm.2, eq_comm]
    · have hr := inRange h hm
      have hout : ¬(op a.val b.val < -t.half ∨ t.half ≤ op a.val b.val) := by grind
      simp [divRem, h, hm, checked_eq_fail_iff, hout, ← and_assoc]

theorem div_eq_ok_iff {a b z : IScalar t} :
    a / b = Result.ok z ↔ b.val ≠ 0 ∧ ¬(a.val = -t.half ∧ b.val = -1) ∧
      z.val = a.val.tdiv b.val := divRem_eq_ok_iff

theorem div_eq_fail_iff {a b : IScalar t} {e : Error} :
    a / b = Result.fail e ↔
      (b.val = 0 ∧ e = .divisionByZero) ∨
      (a.val = -t.half ∧ b.val = -1 ∧ e = .integerOverflow) :=
  divRem_eq_fail_iff (tdiv_in_range a b)

theorem div_of_valid (a b : IScalar t) (hnz : b.val ≠ 0)
    (hmin : ¬(a.val = -t.half ∧ b.val = -1)) :
    a / b = Result.ok ⟨a.val.tdiv b.val, tdiv_in_range a b hnz hmin⟩ :=
  div_eq_ok_iff.mpr ⟨hnz, hmin, rfl⟩

theorem mod_eq_ok_iff {a b z : IScalar t} :
    a % b = Result.ok z ↔ b.val ≠ 0 ∧ ¬(a.val = -t.half ∧ b.val = -1) ∧
      z.val = a.val.tmod b.val := divRem_eq_ok_iff

theorem mod_eq_fail_iff {a b : IScalar t} {e : Error} :
    a % b = Result.fail e ↔
      (b.val = 0 ∧ e = .divisionByZero) ∨
      (a.val = -t.half ∧ b.val = -1 ∧ e = .integerOverflow) :=
  divRem_eq_fail_iff (fun h _ => tmod_in_range a b h)

theorem mod_of_valid (a b : IScalar t) (hnz : b.val ≠ 0)
    (hmin : ¬(a.val = -t.half ∧ b.val = -1)) :
    a % b = Result.ok ⟨a.val.tmod b.val, tmod_in_range a b hnz⟩ :=
  mod_eq_ok_iff.mpr ⟨hnz, hmin, rfl⟩

theorem operations_ne_exhausted (a b : IScalar t) :
    a + b ≠ Result.exhausted ∧ a - b ≠ Result.exhausted ∧ a * b ≠ Result.exhausted ∧
    a / b ≠ Result.exhausted ∧ a % b ≠ Result.exhausted := by
  have h (op : Int → Int → Int) : divRem op a b ≠ .exhausted := by
    unfold divRem
    split
    · simp
    · split <;> simp [checked_ne_exhausted]
  exact ⟨checked_ne_exhausted t (a.val + b.val), checked_ne_exhausted t (a.val - b.val),
    checked_ne_exhausted t (a.val * b.val), h Int.tdiv, h Int.tmod⟩

/-- Independent characterization of truncating division: reconstruction by
    a remainder of smaller magnitude, with the sign of the dividend if nonzero. -/
theorem div_mod_eq_ok_iff {a b q r : IScalar t} :
    (a / b = Result.ok q ∧ a % b = Result.ok r) ↔
      b.val ≠ 0 ∧ ¬(a.val = -t.half ∧ b.val = -1) ∧
      r.val + b.val * q.val = a.val ∧ r.val.natAbs < b.val.natAbs ∧
      (0 ≤ a.val → 0 ≤ r.val) ∧ (a.val ≤ 0 → r.val ≤ 0) := by
  rw [div_eq_ok_iff, mod_eq_ok_iff]
  by_cases hnz : b.val = 0
  · simp [hnz]
  by_cases hmin : a.val = -t.half ∧ b.val = -1
  · simp [hmin]
  simp only [Ne, hnz, hmin, not_false_eq_true, true_and]
  have hq :
      q.val = a.val.tdiv b.val ∧ r.val = a.val.tmod b.val ↔
      a.val.tdiv b.val = q.val ∧ a.val.tmod b.val = r.val :=
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  rw [hq]
  by_cases ha : 0 ≤ a.val
  · rw [Int.tdiv_tmod_unique ha hnz]
    constructor
    · rintro ⟨he, hr, hlt⟩
      refine ⟨he, ?_, fun _ => hr, ?_⟩
      · rw [← Int.ofNat_lt, Int.ofNat_natAbs_of_nonneg hr]
        exact hlt
      · intro hn
        have hz : a.val = 0 := Int.le_antisymm hn ha
        have ht := (Int.tdiv_tmod_unique ha hnz).mpr ⟨he, hr, hlt⟩
        simpa [hz] using Int.le_of_eq ht.2.symm
    · rintro ⟨he, hlt, hr, _⟩
      refine ⟨he, hr ha, ?_⟩
      simpa [Int.ofNat_natAbs_of_nonneg (hr ha)] using Int.ofNat_lt.mpr hlt
  · have han : a.val ≤ 0 := by grind
    rw [Int.tdiv_tmod_unique' han hnz]
    constructor
    · rintro ⟨he, hlt, hr⟩
      refine ⟨he, ?_, fun h => (ha h).elim, fun _ => hr⟩
      rw [← Int.ofNat_lt, Int.ofNat_natAbs_of_nonpos hr]
      grind
    · rintro ⟨he, hlt, _, hr⟩
      have hcast := Int.ofNat_lt.mpr hlt
      rw [Int.ofNat_natAbs_of_nonpos (hr han)] at hcast
      exact ⟨he, by grind, hr han⟩

end IScalar

/-! Integer casts keep the destination-width bits. Decode those bits as unsigned
or two's complement according to the destination, including after extension. -/

theorem IScalarTy.twice_half (t : IScalarTy) : 2 * t.half = (2 ^ t.bits : Nat) := by
  cases t <;> decide

theorem UScalar.wrap_val (t : UScalarTy) (n : Nat) : (wrap t n).val = n % t.size := rfl

theorem IScalar.wrap_val_of_in_range (t : IScalarTy) (n : Int)
    (h : -t.half ≤ n ∧ n < t.half) : (wrap t n).val = n := by
  change (n + t.half) % (2 * t.half) - t.half = n
  rw [Int.emod_eq_of_lt (by grind) (by grind)]
  grind

/-- Interpret the low bits as a nonnegative value below the sign bit, or
    subtract the destination modulus when the sign bit is set. -/
theorem IScalar.wrap_val_low_bits (t : IScalarTy) (n : Int) :
    (wrap t n).val =
      let low := n % (2 ^ t.bits : Nat)
      if low < t.half then low else low - (2 ^ t.bits : Nat) := by
  rw [← t.twice_half]
  let low := n % (2 * t.half)
  change (n + t.half) % (2 * t.half) - t.half =
    if low < t.half then low else low - 2 * t.half
  rw [← Int.emod_add_emod n (2 * t.half) t.half]
  change (low + t.half) % (2 * t.half) - t.half =
    if low < t.half then low else low - 2 * t.half
  have hp : 0 < t.half := by cases t <;> decide
  have h2 : 0 < 2 * t.half := by grind
  have hLow := Int.emod_nonneg n (Int.ne_of_gt h2)
  have hHigh := Int.emod_lt_of_pos n h2
  change 0 ≤ low at hLow
  change low < 2 * t.half at hHigh
  split
  · rw [Int.emod_eq_of_lt (by grind) (by grind)]
    grind
  · rw [← Int.sub_emod_right (low + t.half) (2 * t.half),
      Int.emod_eq_of_lt (by grind) (by grind)]
    grind

theorem IScalar.wrap_val_toInt (t : IScalarTy) (n : Int) :
    (wrap t n).val = (BitVec.ofInt t.bits n).toInt := by
  rw [wrap_val_low_bits, BitVec.toInt_ofInt, Int.bmod_eq_emod]
  have h : (((2 ^ t.bits : Nat) : Int) + 1) / 2 = t.half := by cases t <;> decide
  -- `bmod_eq_emod` writes the sign-bit test as a subtraction.
  rw [h]
  by_cases hlt : n % (2 ^ t.bits : Nat) < t.half
  · simp only [hlt, Int.not_le_of_gt hlt, ite_true, ite_false, Int.natCast_zero, Int.sub_zero]
  · simp only [hlt, Int.le_of_not_gt hlt, ite_true, ite_false]

namespace UScalar

private theorem toNat_of_width (x : UScalar s) : (BitVec.ofNat s.bits x.val).toNat = x.val :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt x.bound)

theorem cast_val (x : UScalar s) (t : UScalarTy) :
    (x.cast t).val = x.val % t.size := rfl

theorem cast_eq_iff {x : UScalar s} {z : UScalar t} :
    x.cast t = z ↔ z.val = x.val % t.size :=
  ⟨fun h => (congrArg UScalar.val h).symm, fun h => val_inj h.symm⟩

theorem cast_val_of_lt (x : UScalar s) (h : x.val < t.size) :
    (x.cast t).val = x.val := Nat.mod_eq_of_lt h

theorem cast_val_of_bits_le (x : UScalar s) (h : s.bits ≤ t.bits) :
    (x.cast t).val = x.val :=
  cast_val_of_lt x (Nat.lt_of_lt_of_le x.bound (Nat.pow_le_pow_right (by decide) h))

/-- `setWidth` truncates or zero-extends the source bits. -/
theorem cast_val_setWidth (x : UScalar s) (t : UScalarTy) :
    (x.cast t).val = ((BitVec.ofNat s.bits x.val).setWidth t.bits).toNat := by
  rw [← BitVec.ofNat_toNat, toNat_of_width]
  exact (BitVec.toNat_ofNat ..).symm

theorem hcast_val (x : UScalar s) (t : IScalarTy) :
    (x.hcast t).val = (BitVec.ofNat t.bits x.val).toInt :=
  IScalar.wrap_val_toInt t x.val

theorem hcast_val_setWidth (x : UScalar s) (t : IScalarTy) :
    (x.hcast t).val = ((BitVec.ofNat s.bits x.val).setWidth t.bits).toInt := by
  rw [← BitVec.ofNat_toNat, toNat_of_width, hcast_val]

theorem hcast_eq_iff {x : UScalar s} {z : IScalar t} :
    x.hcast t = z ↔ z.val = (BitVec.ofNat t.bits x.val).toInt :=
  ⟨fun h => (congrArg IScalar.val h).symm.trans (hcast_val x t),
    fun h => IScalar.val_inj ((hcast_val x t).trans h.symm)⟩

theorem hcast_val_of_lt (x : UScalar s) (h : (x.val : Int) < t.half) :
    (x.hcast t).val = x.val := by
  have hp : 0 < t.half := by cases t <;> decide
  exact IScalar.wrap_val_of_in_range t x.val ⟨by grind, h⟩

theorem hcast_val_of_bits_lt (x : UScalar s) (h : s.bits < t.bits) :
    (x.hcast t).val = x.val := by
  have hb : s.bits < t.bits → (s.size : Int) ≤ t.half := by
    cases s <;> cases t <;> decide
  exact hcast_val_of_lt x (Int.lt_of_lt_of_le (Int.ofNat_lt.mpr x.bound) (hb h))

end UScalar

namespace IScalar

private theorem toInt_of_width (x : IScalar s) : (BitVec.ofInt s.bits x.val).toInt = x.val :=
  BitVec.toInt_ofInt_eq_self (by cases s <;> decide) x.bound.1 x.bound.2

theorem cast_val (x : IScalar s) (t : IScalarTy) :
    (x.cast t).val = (BitVec.ofInt t.bits x.val).toInt :=
  wrap_val_toInt t x.val

/-- `signExtend` truncates when the destination is narrower, and preserves the
    source sign when it is wider. -/
theorem cast_val_signExtend (x : IScalar s) (t : IScalarTy) :
    (x.cast t).val = ((BitVec.ofInt s.bits x.val).signExtend t.bits).toInt := by
  rw [BitVec.signExtend, toInt_of_width, cast_val]

theorem cast_eq_iff {x : IScalar s} {z : IScalar t} :
    x.cast t = z ↔ z.val = (BitVec.ofInt t.bits x.val).toInt :=
  ⟨fun h => (congrArg IScalar.val h).symm.trans (cast_val x t),
    fun h => val_inj ((cast_val x t).trans h.symm)⟩

theorem cast_val_of_in_range (x : IScalar s) (h : -t.half ≤ x.val ∧ x.val < t.half) :
    (x.cast t).val = x.val := wrap_val_of_in_range t x.val h

theorem cast_val_of_bits_le (x : IScalar s) (h : s.bits ≤ t.bits) :
    (x.cast t).val = x.val := by
  have hb : s.bits ≤ t.bits → s.half ≤ t.half := by
    cases s <;> cases t <;> decide
  have := hb h
  obtain ⟨hl, hu⟩ := x.bound
  exact cast_val_of_in_range x ⟨by grind, by grind⟩

theorem hcast_val (x : IScalar s) (t : UScalarTy) :
    ((x.hcast t).val : Int) = x.val % (t.size : Int) := by
  have hp : (0 : Int) < t.size := by cases t <;> decide
  have hn := Int.emod_nonneg x.val (Int.ne_of_gt hp)
  have he := Int.toNat_of_nonneg hn
  have hl := Int.emod_lt_of_pos x.val hp
  change (((x.val % (t.size : Int)).toNat % t.size : Nat) : Int) = _
  rw [Nat.mod_eq_of_lt, he]
  exact Int.ofNat_lt.mp (he.symm ▸ hl)

theorem hcast_val_signExtend (x : IScalar s) (t : UScalarTy) :
    (x.hcast t).val = ((BitVec.ofInt s.bits x.val).signExtend t.bits).toNat := by
  rw [BitVec.signExtend, toInt_of_width, BitVec.toNat_ofInt]
  exact congrArg Int.toNat (hcast_val x t)

theorem hcast_eq_iff {x : IScalar s} {z : UScalar t} :
    x.hcast t = z ↔ (z.val : Int) = x.val % (t.size : Int) := by
  rw [← hcast_val]
  exact ⟨fun h => congrArg (fun y : UScalar t => (y.val : Int)) h.symm,
    fun h => UScalar.val_inj (Int.ofNat_inj.mp h.symm)⟩

theorem hcast_val_of_in_range (x : IScalar s)
    (h : -(t.size : Int) ≤ x.val ∧ x.val < (t.size : Int)) :
    ((x.hcast t).val : Int) = if 0 ≤ x.val then x.val else x.val + (t.size : Int) := by
  rw [hcast_val]
  split
  · exact Int.emod_eq_of_lt ‹_› h.2
  · rw [← Int.add_emod_right x.val (t.size : Int), Int.emod_eq_of_lt (by grind) (by grind)]

theorem hcast_val_of_bits_le (x : IScalar s) (h : s.bits ≤ t.bits) :
    ((x.hcast t).val : Int) = if 0 ≤ x.val then x.val else x.val + (t.size : Int) := by
  have hb : s.bits ≤ t.bits → s.half ≤ (t.size : Int) := by
    cases s <;> cases t <;> decide
  have := hb h
  obtain ⟨hl, hu⟩ := x.bound
  exact hcast_val_of_in_range x ⟨by grind, by grind⟩

end IScalar

section Reductions

-- Compare full results with constructors so these checks exercise computation
-- in the kernel, independently of the arithmetic and cast theorems.
private theorem reduce_checked_u8 :
    UScalar.checked .U8 255 = .ok ⟨255, by decide⟩ ∧
    UScalar.checked .U8 256 = .fail .integerOverflow := ⟨rfl, rfl⟩

private theorem reduce_checked_i8 :
    IScalar.checked .I8 (-129) = .fail .integerOverflow ∧
    IScalar.checked .I8 (-128) = .ok ⟨-128, by decide⟩ ∧
    IScalar.checked .I8 127 = .ok ⟨127, by decide⟩ ∧
    IScalar.checked .I8 128 = .fail .integerOverflow := ⟨rfl, rfl, rfl, rfl⟩

private theorem reduce_u16_add :
    let one : Std.U16 := ⟨1, by decide⟩
    (⟨65534, by decide⟩ : Std.U16) + one = Result.ok ⟨65535, by decide⟩ ∧
    (⟨65535, by decide⟩ : Std.U16) + one = Result.fail .integerOverflow :=
  ⟨rfl, rfl⟩

private theorem reduce_u32_mul :
    (⟨65535, by decide⟩ : Std.U32) * (⟨65537, by decide⟩ : Std.U32) =
      Result.ok ⟨4294967295, by decide⟩ ∧
    (⟨65536, by decide⟩ : Std.U32) * (⟨65536, by decide⟩ : Std.U32) = Result.fail .integerOverflow :=
  ⟨rfl, rfl⟩

private theorem reduce_u64_sub :
    let zero : Std.U64 := ⟨0, by decide⟩
    zero - zero = Result.ok ⟨0, by decide⟩ ∧
    zero - (⟨1, by decide⟩ : Std.U64) = Result.fail .integerOverflow :=
  ⟨rfl, rfl⟩

private theorem reduce_u128_div_mod :
    let max : Std.U128 := ⟨340282366920938463463374607431768211455, by decide⟩
    let two : Std.U128 := ⟨2, by decide⟩
    let zero : Std.U128 := ⟨0, by decide⟩
    max / two = Result.ok ⟨170141183460469231731687303715884105727, by decide⟩ ∧
    max % two = Result.ok ⟨1, by decide⟩ ∧
    max / zero = Result.fail .divisionByZero ∧
    max % zero = Result.fail .divisionByZero :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem reduce_usize_add :
    let one : Std.Usize := ⟨1, by decide⟩
    (⟨18446744073709551614, by decide⟩ : Std.Usize) + one =
      Result.ok ⟨18446744073709551615, by decide⟩ ∧
    (⟨18446744073709551615, by decide⟩ : Std.Usize) + one =
      Result.fail .integerOverflow :=
  ⟨rfl, rfl⟩

private theorem reduce_i16_add :
    let negOne : Std.I16 := ⟨-1, by decide⟩
    (⟨-32767, by decide⟩ : Std.I16) + negOne = Result.ok ⟨-32768, by decide⟩ ∧
    (⟨-32768, by decide⟩ : Std.I16) + negOne = Result.fail .integerOverflow :=
  ⟨rfl, rfl⟩

private theorem reduce_i32_mul :
    (⟨-1073741824, by decide⟩ : Std.I32) * (⟨2, by decide⟩ : Std.I32) =
      Result.ok ⟨-2147483648, by decide⟩ ∧
    (⟨-2147483648, by decide⟩ : Std.I32) * (⟨-1, by decide⟩ : Std.I32) =
      Result.fail .integerOverflow :=
  ⟨rfl, rfl⟩

private theorem reduce_i64_sub :
    let negOne : Std.I64 := ⟨-1, by decide⟩
    (⟨9223372036854775806, by decide⟩ : Std.I64) - negOne =
      Result.ok ⟨9223372036854775807, by decide⟩ ∧
    (⟨9223372036854775807, by decide⟩ : Std.I64) - negOne =
      Result.fail .integerOverflow :=
  ⟨rfl, rfl⟩

private theorem reduce_i128_div_mod_min :
    let min : Std.I128 := ⟨-170141183460469231731687303715884105728, by decide⟩
    let negOne : Std.I128 := ⟨-1, by decide⟩
    let one : Std.I128 := ⟨1, by decide⟩
    let zero : Std.I128 := ⟨0, by decide⟩
    min / negOne = Result.fail .integerOverflow ∧
    min % negOne = Result.fail .integerOverflow ∧
    min / one = Result.ok ⟨-170141183460469231731687303715884105728, by decide⟩ ∧
    min % one = Result.ok ⟨0, by decide⟩ ∧
    min / zero = Result.fail .divisionByZero ∧
    min % zero = Result.fail .divisionByZero :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem reduce_i8_div_mod_truncating :
    let negSeven : Std.I8 := ⟨-7, by decide⟩
    let seven : Std.I8 := ⟨7, by decide⟩
    let three : Std.I8 := ⟨3, by decide⟩
    let negThree : Std.I8 := ⟨-3, by decide⟩
    negSeven / three = Result.ok ⟨-2, by decide⟩ ∧
    negSeven % three = Result.ok ⟨-1, by decide⟩ ∧
    seven / negThree = Result.ok ⟨-2, by decide⟩ ∧
    seven % negThree = Result.ok ⟨1, by decide⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem reduce_isize_div_mod :
    let min : Std.Isize := ⟨-9223372036854775808, by decide⟩
    let negOne : Std.Isize := ⟨-1, by decide⟩
    min / negOne = Result.fail .integerOverflow ∧
    min % negOne = Result.fail .integerOverflow ∧
    min / (⟨-2, by decide⟩ : Std.Isize) = Result.ok ⟨4611686018427387904, by decide⟩ :=
  ⟨rfl, rfl, rfl⟩

private theorem reduce_cast_unsigned :
    UScalar.cast .U8 (⟨256, by decide⟩ : Std.U16) = ⟨0, by decide⟩ ∧
    UScalar.cast .Usize (⟨255, by decide⟩ : Std.U8) = ⟨255, by decide⟩ :=
  ⟨rfl, rfl⟩

private theorem reduce_cast_unsigned_to_signed :
    UScalar.hcast .I8 (⟨384, by decide⟩ : Std.U16) = ⟨-128, by decide⟩ ∧
    UScalar.hcast .I16 (⟨255, by decide⟩ : Std.U8) = ⟨255, by decide⟩ ∧
    UScalar.hcast .Isize (⟨18446744073709551615, by decide⟩ : Std.Usize) = ⟨-1, by decide⟩ :=
  ⟨rfl, rfl, rfl⟩

private theorem reduce_cast_signed :
    IScalar.cast .I8 (⟨-129, by decide⟩ : Std.I16) = ⟨127, by decide⟩ ∧
    IScalar.cast .I128 (⟨-128, by decide⟩ : Std.I8) = ⟨-128, by decide⟩ :=
  ⟨rfl, rfl⟩

private theorem reduce_cast_signed_to_unsigned :
    IScalar.hcast .U8 (⟨-257, by decide⟩ : Std.I16) = ⟨255, by decide⟩ ∧
    IScalar.hcast .U16 (⟨-128, by decide⟩ : Std.I8) = ⟨65408, by decide⟩ ∧
    IScalar.hcast .Usize (⟨-1, by decide⟩ : Std.Isize) = ⟨18446744073709551615, by decide⟩ :=
  ⟨rfl, rfl, rfl⟩

end Reductions
end Aeneas.Bounded
