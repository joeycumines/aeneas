module
public import Aeneas.Bounded.CollectionLaws

/-!
# Allocation arithmetic for the bounded live-element model

The Rust references are relative to `library/` at rustc
`739adecd444342128b4ef32cbbd8352856cb1651` (nightly-2026-11-25,
`aarch64-apple-darwin`). The propositions below track the *reported*
capacity of a `Vec`; the bounded operations still compute with live lists.

* `alloc/src/raw_vec/mod.rs:28,40,590–595,639–640`: the stored capacity has
  no high bit. `new` allocates nothing. A ZST stores zero but reports
  `usize::MAX`, regardless of the requested capacity.
* `raw_vec/mod.rs:466–503,524–554,565–586,654–667,794–795,814–833,926–940`:
  `needs_to_grow` compares the additional count with capacity minus length.
  Both growth paths reject ZST overflow, then check the sum for non-ZSTs.
  Amortized growth takes the maximum of that sum, twice the stored capacity
  and the minimum (8, 4 or 1 at `:168–176`); exact growth uses the sum.
  `layout_array` checks the multiplication and layout before requesting
  memory. Zero bytes in `with_capacity_in` bypass the allocator. On growth,
  `current_memory` reconstructs the old byte layout; an existing allocation
  grows at the same alignment, and an unallocated vector allocates.
  The pointer and capacity are updated only after success. `try_reserve*`
  returns `CapacityOverflow` or `AllocError`; infallible wrappers panic
  on the former and call `handle_alloc_error` on the latter (the default
  `std` handler aborts; `alloc/src/alloc.rs:648–688`).
* `core/src/alloc/layout.rs:69–98,532–539,565–593` and
  `core/src/mem/alignment.rs:7–11,162–175`: alignment is a nonzero power
  of two; the constructor uses `2^63 - align` as its byte ceiling.
  The proof below derives this tighter-looking ceiling from the byte
  bound for packed multiples of the alignment. `Layout::array` checks
  by division; `RawVec` uses `repeat_packed`, which checks by multiplication.
* `alloc/src/vec/mod.rs:997–1012,2927–2937,3019–3050,3729–3731,4116–4119,
  4361–4389`, `alloc/src/vec/spec_extend.rs:22–28,41–60`, and
  `alloc/src/slice.rs:372–460`: push grows before writing. A full ZST push
  calls `grow_one` with the stored zero capacity, but `grow_amortized`
  rejects on its ZST check before using that count. Pop reads
  after decrementing a nonempty length without changing capacity. Both
  clone paths in `to_vec` request the slice length before copying/cloning;
  `Vec::clone` first clones the allocator (`Global` is a unit struct with
  derived clone, `alloc/src/alloc.rs:82–86`). The general `to_vec` path
  enumerates at most `usize::MAX` entries and increments its counter only
  after finding one (`core/src/iter/adapters/enumerate.rs:68–84`).
  Generic slice extension uses
  `Cloned<slice::Iter>` with exact `TrustedLen` size hints
  (`core/src/iter/adapters/cloned.rs:41–65,143–148`,
  `core/src/slice/iter/macros.rs:213–216,268–282,476–477`).
  It reserves once before any element clone, then writes and advances the
  initialized length in source order; on unwind the length guard commits
  the initialized prefix (`alloc/src/vec/set_len_on_drop.rs:11–32`).
  Trivial clones reserve first, then bulk-copy the source and advance the
  length. Rust's `TrivialClone` contract justifies the copy specialization
  (`core/src/clone.rs:253–283`); a value-level identity in Lean does not
  establish the effects or failure behavior of an arbitrary Rust clone.

The connection to Rust uses its target layout facts (`size_of::<T>()`,
`align_of::<T>()`), the compiler (including the unsigned arithmetic
intrinsics in `core/src/num/uint_macros.rs:1031–1044,1428–1431,2783–2785`),
and the pointer/allocator contracts for provenance, initialization and
aliasing. Supply the layout of the actual Rust monomorphization.
An admissible request still needs a terminating, successful allocation
or reallocation for the particular nonzero layout, when requested.
`Global`'s runtime path uses the linked allocator and can return
`AllocError` (`alloc/src/alloc.rs:329–337,360–389`). Nested allocations and
effects of element clones must be justified separately. No Lean theorem
here supplies memory, models unwinding, or equates allocation failure
with `Bounded.Error.maximumSizeExceeded`.
-/

public section
namespace Aeneas.Bounded.Capacity

abbrev usizeLimit : Nat := UScalarTy.Usize.size
abbrev usizeMax : Nat := 18446744073709551615
abbrev isizeMax : Nat := 9223372036854775807

/-- Rust's layout for a sized element, supplied for the actual monomorphization. -/
structure ElementLayout (elemBytes alignment : Nat) : Prop where
  powerOfTwo : ∃ exponent ≤ 63, alignment = 2 ^ exponent
  dividesSize : alignment ∣ elemBytes
  sizeFits : elemBytes ≤ isizeMax

/-- Equally applicable to a valid slice's live length and to a requested
    capacity. The byte condition imposes no restriction for ZSTs. -/
def LengthFits (elemBytes count : Nat) : Prop :=
  count < usizeLimit ∧ count * elemBytes ≤ isizeMax

/-- Arithmetic invariant on a reported capacity, without asserting that
    an allocation of this capacity exists. -/
def LegalCapacity (elemBytes capacity : Nat) : Prop :=
  LengthFits elemBytes capacity ∧ (elemBytes = 0 → capacity = usizeMax)

def VecState (elemBytes length capacity : Nat) : Prop :=
  length ≤ capacity ∧ LegalCapacity elemBytes capacity

theorem LengthFits.mono {elemBytes count upper : Nat} (h : LengthFits elemBytes upper)
    (le : count ≤ upper) : LengthFits elemBytes count :=
  ⟨Nat.lt_of_le_of_lt le h.1, Nat.le_trans (Nat.mul_le_mul_right elemBytes le) h.2⟩

theorem LengthFits.of_byte_bound {elemBytes count : Nat} (positive : 0 < elemBytes)
    (bytes : count * elemBytes ≤ isizeMax) : LengthFits elemBytes count :=
  ⟨alloc.vec.usize_length_of_nonzero_byte_bound positive bytes, bytes⟩

theorem LengthFits.bytes_fit_usize {elemBytes count : Nat} (h : LengthFits elemBytes count) :
    count * elemBytes < usizeLimit :=
  Nat.lt_of_le_of_lt h.2 (by decide)

theorem VecState.length_fits {elemBytes length capacity : Nat}
    (h : VecState elemBytes length capacity) : LengthFits elemBytes length :=
  h.2.1.mono h.1

theorem VecState.shorten {elemBytes length capacity shorter : Nat}
    (h : VecState elemBytes length capacity) (le : shorter ≤ length) :
    VecState elemBytes shorter capacity :=
  ⟨Nat.le_trans le h.1, h.2⟩

theorem ElementLayout.alignment_bounds {elemBytes alignment : Nat}
    (h : ElementLayout elemBytes alignment) : 0 < alignment ∧ alignment ≤ isizeMax + 1 := by
  obtain ⟨exponent, bound, rfl⟩ := h.powerOfTwo
  exact ⟨Nat.pow_pos (by decide), Nat.pow_le_pow_right (by decide) bound⟩

/-- A packed byte count is aligned and needs no trailing padding. The
    gap to `2^63` is itself a multiple of the alignment, so a strictly
    positive gap is at least one alignment unit. -/
theorem packed_byte_bound_iff {elemBytes alignment count : Nat}
    (layout : ElementLayout elemBytes alignment) :
    count * elemBytes ≤ isizeMax + 1 - alignment ↔ count * elemBytes ≤ isizeMax := by
  obtain ⟨alignPos, alignLe⟩ := layout.alignment_bounds
  constructor
  · intro fits
    have sumLe := (Nat.le_sub_iff_add_le alignLe).mp fits
    exact Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right alignPos) sumLe)
  · intro fits
    have bytesLt := Nat.lt_succ_iff.mpr fits
    have alignDvd : alignment ∣ isizeMax + 1 := by
      obtain ⟨exponent, bound, rfl⟩ := layout.powerOfTwo
      exact Nat.pow_dvd_pow 2 bound
    have bytesDvd := Nat.dvd_mul_left_of_dvd layout.dividesSize count
    have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt bytesLt) (Nat.dvd_sub alignDvd bytesDvd)
    have sumLe := (Nat.le_sub_iff_add_le (Nat.le_of_lt bytesLt)).mp gap
    rw [Nat.add_comm alignment (count * elemBytes)] at sumLe
    exact (Nat.le_sub_iff_add_le alignLe).mpr sumLe

/-- Arithmetic checks inside `repeat_packed` on a representable count.
    Success of both checks is independent of allocator success. -/
theorem repeat_packed_checks_iff {elemBytes alignment count : Nat}
    (layout : ElementLayout elemBytes alignment) (countFits : count < usizeLimit) :
    (count * elemBytes < usizeLimit ∧ count * elemBytes ≤ isizeMax + 1 - alignment) ↔
      LengthFits elemBytes count := by
  rw [packed_byte_bound_iff layout]
  exact ⟨fun h => ⟨countFits, h.2⟩, fun h => ⟨h.bytes_fit_usize, h.2⟩⟩

theorem layout_array_check_iff {elemBytes alignment count : Nat}
    (layout : ElementLayout elemBytes alignment) (countFits : count < usizeLimit) :
    (elemBytes = 0 ∨ count ≤ (isizeMax + 1 - alignment) / elemBytes) ↔
      LengthFits elemBytes count := by
  by_cases zero : elemBytes = 0
  · subst elemBytes
    simp [LengthFits, countFits]
  · rw [or_iff_right zero, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero),
      packed_byte_bound_iff layout]
    exact ⟨fun bytes => ⟨countFits, bytes⟩, And.right⟩

/-- `wrapping_sub` here is ordinary subtraction: the vector invariant
    establishes `length ≤ capacity`. This comparison does not evaluate
    the sum in Rust and remains valid when the sum would overflow. -/
theorem needs_to_grow_iff {elemBytes length capacity additional : Nat}
    (state : VecState elemBytes length capacity) :
    capacity - length < additional ↔ capacity < length + additional := by
  rw [← Nat.add_lt_add_iff_right (k := length), Nat.sub_add_cancel state.1, Nat.add_comm additional]

theorem LegalCapacity.double_fits {elemBytes capacity : Nat} (h : LegalCapacity elemBytes capacity)
    (positive : 0 < elemBytes) : 2 * capacity < usizeLimit := by
  have capLe : capacity ≤ isizeMax :=
    Nat.le_trans (Nat.le_mul_of_pos_right capacity positive) h.1.2
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 capLe) (by decide)

/-- Minimum requested capacity on a non-ZST growth path. -/
inductive MinNonzeroCapacity : Nat → Nat → Prop where
  | byte : MinNonzeroCapacity 1 8
  | small (aboveByte : 1 < elemBytes) (atMostKiB : elemBytes ≤ 1024) :
      MinNonzeroCapacity elemBytes 4
  | large (aboveKiB : 1024 < elemBytes) : MinNonzeroCapacity elemBytes 1

theorem MinNonzeroCapacity.exists_of_pos {elemBytes : Nat} (positive : 0 < elemBytes) :
    ∃ minimum, MinNonzeroCapacity elemBytes minimum := by
  rcases Nat.eq_or_lt_of_le positive with one | aboveByte
  · exact ⟨8, one ▸ .byte⟩
  · by_cases small : elemBytes ≤ 1024
    · exact ⟨4, .small aboveByte small⟩
    · exact ⟨1, .large (Nat.lt_of_not_ge small)⟩

theorem MinNonzeroCapacity.le_eight {elemBytes minimum : Nat}
    (h : MinNonzeroCapacity elemBytes minimum) : minimum ≤ 8 := by
  cases h
  · decide
  · decide
  · decide

theorem MinNonzeroCapacity.unique {elemBytes a b : Nat} (x : MinNonzeroCapacity elemBytes a)
    (y : MinNonzeroCapacity elemBytes b) : a = b := by
  cases x <;> cases y <;> first
  | rfl
  | exact (Nat.lt_irrefl 1 ‹1 < 1›).elim
  | exact (Nat.not_lt_of_ge (show 1 ≤ 1024 by decide) ‹1024 < 1›).elim
  | exact (Nat.not_lt_of_ge ‹_ ≤ 1024› ‹1024 < _›).elim

/-- The capacity selected after a successful checked sum in `grow_amortized`. -/
def AmortizedChoice (elemBytes current required next : Nat) : Prop :=
  ∃ minimum, MinNonzeroCapacity elemBytes minimum ∧
    next = max minimum (max (2 * current) required)

theorem AmortizedChoice.required_le {elemBytes current required next : Nat}
    (h : AmortizedChoice elemBytes current required next) : required ≤ next := by
  obtain ⟨minimum, _, rfl⟩ := h
  exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right minimum _)

theorem AmortizedChoice.unique {elemBytes current required a b : Nat}
    (x : AmortizedChoice elemBytes current required a)
    (y : AmortizedChoice elemBytes current required b) : a = b := by
  obtain ⟨_, firstChoice, rfl⟩ := x
  obtain ⟨_, secondChoice, rfl⟩ := y
  rw [firstChoice.unique secondChoice]

theorem AmortizedChoice.fits_usize {elemBytes current required next : Nat}
    (h : AmortizedChoice elemBytes current required next)
    (capacity : LegalCapacity elemBytes current) (positive : 0 < elemBytes)
    (sumFits : required < usizeLimit) : next < usizeLimit := by
  obtain ⟨minimum, chosen, rfl⟩ := h
  have minimumFits := Nat.lt_of_le_of_lt chosen.le_eight (show 8 < usizeLimit by decide)
  exact Nat.max_lt.mpr ⟨minimumFits, Nat.max_lt.mpr ⟨capacity.double_fits positive, sumFits⟩⟩

/-- Sufficient for any legally allocated current capacity. In the
    no-growth branch the old layout is already legal; in the growth branch
    `current < required`, so a large spare capacity never gets doubled. -/
def UniformAmortizedBound (elemBytes required : Nat) : Prop :=
  required < usizeLimit ∧ max 8 (2 * required) * elemBytes ≤ isizeMax

theorem UniformAmortizedBound.mono {elemBytes required upper : Nat}
    (h : UniformAmortizedBound elemBytes upper) (le : required ≤ upper) :
    UniformAmortizedBound elemBytes required := by
  have capLe : max 8 (2 * required) ≤ max 8 (2 * upper) :=
    Nat.max_le.mpr ⟨Nat.le_max_left ..,
      Nat.le_trans (Nat.mul_le_mul_left 2 le) (Nat.le_max_right ..)⟩
  exact ⟨Nat.lt_of_le_of_lt le h.1, Nat.le_trans (Nat.mul_le_mul_right elemBytes capLe) h.2⟩

theorem AmortizedChoice.byte_bound {elemBytes current required next : Nat}
    (h : AmortizedChoice elemBytes current required next) (grows : current < required)
    (fits : UniformAmortizedBound elemBytes required) : next * elemBytes ≤ isizeMax := by
  obtain ⟨minimum, chosen, rfl⟩ := h
  have doubleLe := Nat.mul_le_mul_left 2 (Nat.le_of_lt grows)
  have requiredLe : required ≤ 2 * required := by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right required (by decide)
  have capLe : max minimum (max (2 * current) required) ≤ max 8 (2 * required) :=
    Nat.max_le.mpr ⟨Nat.le_trans chosen.le_eight (Nat.le_max_left ..),
      Nat.le_trans (Nat.max_le.mpr ⟨doubleLe, requiredLe⟩) (Nat.le_max_right ..)⟩
  exact Nat.le_trans (Nat.mul_le_mul_right elemBytes capLe) fits.2

/-- Arithmetic of a successful amortized reserve. The length remains
    unchanged by reserve itself; `length + additional` is the available
    post-reserve length. The grow constructor requests a nonzero layout. -/
inductive AmortizedReserve (elemBytes length current additional : Nat) : Nat → Prop where
  | spare (fits : length + additional ≤ current) :
      AmortizedReserve elemBytes length current additional current
  | grow (grows : current < length + additional)
      (choice : AmortizedChoice elemBytes current (length + additional) next)
      (positive : 0 < elemBytes) (fits : LengthFits elemBytes next) :
      AmortizedReserve elemBytes length current additional next

theorem AmortizedReserve.post {elemBytes length current additional next : Nat}
    (h : AmortizedReserve elemBytes length current additional next)
    (state : VecState elemBytes length current) : VecState elemBytes (length + additional) next := by
  cases h
  · exact ⟨‹length + additional ≤ current›, state.2⟩
  · exact ⟨AmortizedChoice.required_le ‹AmortizedChoice elemBytes current (length + additional) _›,
      ‹LengthFits elemBytes _›, fun zero => (Nat.ne_of_gt ‹0 < elemBytes› zero).elim⟩

/-- Once growth is needed, these are precisely the arithmetic checks:
    ZST rejection, the `checked_add` limit, and the selected byte size.
    The candidate's width is already covered by the checked sum and
    `LegalCapacity.double_fits`. The byte check then implies that its
    multiplication fits and the aligned layout is admissible. -/
theorem amortized_growth_iff {elemBytes length current additional next : Nat}
    (state : VecState elemBytes length current) (grows : current < length + additional)
    (choice : AmortizedChoice elemBytes current (length + additional) next) :
    AmortizedReserve elemBytes length current additional next ↔
      0 < elemBytes ∧ length + additional < usizeLimit ∧ next * elemBytes ≤ isizeMax := by
  constructor
  · intro reserve
    have post := reserve.post state
    cases reserve
    · exact (Nat.not_lt_of_ge ‹length + additional ≤ current› grows).elim
    · exact ⟨‹0 < elemBytes›, post.length_fits.1, post.2.1.2⟩
  · rintro ⟨positive, sumFits, bytes⟩
    exact .grow grows choice positive ⟨choice.fits_usize state.2 positive sumFits, bytes⟩

theorem amortized_reserve_of_uniform_bound {elemBytes length current additional : Nat}
    (state : VecState elemBytes length current)
    (fits : UniformAmortizedBound elemBytes (length + additional)) :
    ∃ next, AmortizedReserve elemBytes length current additional next := by
  by_cases spare : length + additional ≤ current
  · exact ⟨current, .spare spare⟩
  · have grows := Nat.lt_of_not_ge spare
    have positive : 0 < elemBytes := by
      apply Nat.pos_of_ne_zero
      intro zero
      have over : usizeMax < length + additional := by
        rw [← state.2.2 zero]
        exact grows
      exact Nat.not_lt_of_ge (alloc.vec.usize_length_iff_le_max.mp fits.1) over
    obtain ⟨minimum, chosen⟩ := MinNonzeroCapacity.exists_of_pos positive
    have choice : AmortizedChoice elemBytes current (length + additional)
        (max minimum (max (2 * current) (length + additional))) := ⟨minimum, chosen, rfl⟩
    exact ⟨_, .grow grows choice positive
      ⟨choice.fits_usize state.2 positive fits.1, choice.byte_bound grows fits⟩⟩

theorem AmortizedReserve.rejects_count_overflow {elemBytes length current additional : Nat}
    (state : VecState elemBytes length current) (overflow : usizeLimit ≤ length + additional) :
    ¬ ∃ next, AmortizedReserve elemBytes length current additional next := by
  rintro ⟨_, reserve⟩
  exact Nat.not_lt_of_ge overflow (reserve.post state).length_fits.1

theorem AmortizedReserve.rejects_byte_overflow {elemBytes length current additional candidate : Nat}
    (grows : current < length + additional)
    (chosen : AmortizedChoice elemBytes current (length + additional) candidate)
    (overflow : isizeMax < candidate * elemBytes) :
    ¬ ∃ next, AmortizedReserve elemBytes length current additional next := by
  rintro ⟨next, reserve⟩
  cases reserve
  · exact Nat.not_lt_of_ge ‹length + additional ≤ current› grows
  · have eq := chosen.unique ‹AmortizedChoice elemBytes current (length + additional) _›
    have fits : LengthFits elemBytes _ := ‹LengthFits elemBytes _›
    rw [eq] at overflow
    exact Nat.not_lt_of_ge fits.2 overflow

/-- The reported ZST capacity never changes, and no allocation is possible.
    Count overflow reaches Rust's ZST-specific rejection before checked add. -/
theorem zst_amortized_reserve_iff {length additional next : Nat} :
    AmortizedReserve 0 length usizeMax additional next ↔
      length + additional < usizeLimit ∧ next = usizeMax := by
  constructor
  · intro h
    cases h
    · exact ⟨alloc.vec.usize_length_iff_le_max.mpr ‹length + additional ≤ usizeMax›, rfl⟩
    · exact (Nat.lt_irrefl 0 ‹0 < 0›).elim
  · rintro ⟨fits, rfl⟩
    exact .spare (alloc.vec.usize_length_iff_le_max.mp fits)

/-- For exact reserve the final length bound is both necessary and
    sufficient for the arithmetic. A fitting old capacity is retained.
    When allocation is needed, the next capacity is the requested total. -/
theorem reserve_exact_iff {elemBytes length current additional : Nat}
    (state : VecState elemBytes length current) :
    VecState elemBytes (length + additional) (max current (length + additional)) ↔
      LengthFits elemBytes (length + additional) := by
  refine ⟨VecState.length_fits, fun fits => ?_⟩
  by_cases spare : length + additional ≤ current
  · rw [Nat.max_eq_left spare]
    exact ⟨spare, state.2⟩
  · rw [Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge spare))]
    refine ⟨Nat.le_refl _, fits, fun zero => ?_⟩
    have requiredLe : length + additional ≤ usizeMax :=
      alloc.vec.usize_length_iff_le_max.mp fits.1
    rw [← state.2.2 zero] at requiredLe
    exact (spare requiredLe).elim

/-- `with_capacity_in` used by `to_vec` and `Vec::clone` starts empty and
    can subsequently initialize the entire requested prefix without growth. -/
theorem exact_initialization {elemBytes count : Nat} (fits : LengthFits elemBytes count) :
    ∃ capacity, VecState elemBytes count capacity ∧
      (elemBytes = 0 → capacity = usizeMax) ∧ (0 < elemBytes → capacity = count) := by
  by_cases zero : elemBytes = 0
  · subst elemBytes
    exact ⟨usizeMax, ⟨alloc.vec.usize_length_iff_le_max.mp fits.1,
      ⟨by decide, by decide⟩, fun _ => rfl⟩, fun _ => rfl, fun h => (Nat.lt_irrefl 0 h).elim⟩
  · exact ⟨count, ⟨Nat.le_refl _, fits, fun h => (zero h).elim⟩, fun h => (zero h).elim, fun _ => rfl⟩

open alloc.vec

theorem vec_new (α : Type u) (elemBytes : Nat) :
    ∃ capacity, VecState elemBytes (Vec.new α).val.length capacity ∧
      (elemBytes = 0 → capacity = usizeMax) ∧ (0 < elemBytes → capacity = 0) :=
  exact_initialization (count := 0) ⟨by decide, by simp⟩

theorem vec_clone {inst : core.clone.Clone α} {v : Vec α} {elemBytes capacity : Nat}
    (state : VecState elemBytes v.val.length capacity) {ys : List α}
    (clones : ClonesTo inst v.val ys) :
    ∃ out : Vec α, CloneVec.clone inst v = .ok out ∧ out.val = ys ∧
      ∃ next, VecState elemBytes out.val.length next ∧
        (elemBytes = 0 → next = usizeMax) ∧ (0 < elemBytes → next = v.val.length) := by
  have bound : ys.length < usizeLimit := clones.length_eq ▸ state.length_fits.1
  refine ⟨⟨ys, bound⟩, CloneVec.clone_eq_ok_iff.mpr clones, rfl, ?_⟩
  rw [show ys.length = v.val.length from clones.length_eq]
  exact exact_initialization state.length_fits

theorem slice_to_vec {inst : core.clone.Clone α} {s : Slice α} {elemBytes : Nat}
    (fits : LengthFits elemBytes s.val.length) {ys : List α} (clones : ClonesTo inst s.val ys) :
    ∃ out : Vec α, alloc.slice.Slice.to_vec inst s = .ok out ∧ out.val = ys ∧
      ∃ next, VecState elemBytes out.val.length next ∧
        (elemBytes = 0 → next = usizeMax) ∧ (0 < elemBytes → next = s.val.length) := by
  obtain ⟨capacity, state, _, _⟩ := exact_initialization fits
  exact vec_clone state clones

theorem push_needs_to_grow_iff {elemBytes length current : Nat}
    (state : VecState elemBytes length current) : current < length + 1 ↔ length = current :=
  ⟨fun h => Nat.le_antisymm state.1 (Nat.lt_succ_iff.mp h), fun h => h ▸ Nat.lt_succ_self _⟩

/-- Once the Rust allocation obligation for this reserve is met, the
    live-element push has the same arithmetic domain and preserves it. -/
theorem vec_push {elemBytes current next : Nat} (v : Vec α) (x : α)
    (state : VecState elemBytes v.val.length current)
    (reserve : AmortizedReserve elemBytes v.val.length current 1 next) :
    ∃ out : Vec α, v.push x = .ok out ∧ out.val = v.val ++ [x] ∧
      VecState elemBytes out.val.length next := by
  have post := reserve.post state
  refine ⟨⟨v.val ++ [x], by simpa using post.length_fits.1⟩, Vec.push_eq_ok_iff.mpr rfl, rfl, ?_⟩
  simpa using post

theorem vec_extend_from_slice {elemBytes current next : Nat}
    (v : Vec α) (s : Slice α) (inst : core.clone.Clone α)
    (state : VecState elemBytes v.val.length current)
    (reserve : AmortizedReserve elemBytes v.val.length current s.val.length next)
    {ys : List α} (clones : ClonesTo inst s.val ys) :
    ∃ out : Vec α, v.extend_from_slice inst s = .ok out ∧ out.val = v.val ++ ys ∧
      VecState elemBytes out.val.length next := by
  have post := reserve.post state
  refine ⟨⟨v.val ++ ys, by simpa [clones.length_eq] using post.length_fits.1⟩,
    Vec.extend_from_slice_eq_ok_iff.mpr ⟨post.length_fits.1, ys, clones, rfl⟩, rfl, ?_⟩
  simpa [clones.length_eq] using post

theorem vec_extend_from_slice_identity {elemBytes current next : Nat}
    (v : Vec α) (s : Slice α) (inst : core.clone.Clone α)
    (state : VecState elemBytes v.val.length current)
    (reserve : AmortizedReserve elemBytes v.val.length current s.val.length next)
    (identity : ∀ x ∈ s.val, inst.clone x = .ok x) :
    ∃ out : Vec α, v.extend_from_slice inst s = .ok out ∧ out.val = v.val ++ s.val ∧
      VecState elemBytes out.val.length next :=
  vec_extend_from_slice v s inst state reserve (ClonesTo.self_iff.mpr identity)

theorem vec_pop {elemBytes capacity : Nat} (v : Vec α)
    (state : VecState elemBytes v.val.length capacity) :
    ∃ out : Vec α, v.pop = .ok (v.val.getLast?, out) ∧ out.val = v.val.dropLast ∧
      VecState elemBytes out.val.length capacity ∧
      (0 < v.val.length → out.val.length < capacity) := by
  have shortened : v.val.dropLast.length ≤ v.val.length := by
    rw [List.length_dropLast]
    exact Nat.sub_le ..
  refine ⟨⟨v.val.dropLast, Nat.lt_of_le_of_lt shortened v.bound⟩, Vec.pop_eq v, rfl, state.shorten shortened, ?_⟩
  intro nonempty
  rw [List.length_dropLast]
  exact Nat.lt_of_lt_of_le (Nat.sub_lt nonempty (by decide)) state.1

/-- At the first byte-Vec capacity whose doubling exceeds `isize::MAX`,
    the next element fits exactly but amortized reserve still rejects.
    The doubling fits `usize`; it is the packed layout that fails. -/
theorem exact_length_fits_but_doubling_rejects :
    VecState 1 (2^62) (2^62) ∧ LengthFits 1 (2^62 + 1) ∧ (2 * 2^62 : Nat) < usizeLimit ∧
      ¬ ∃ next, AmortizedReserve 1 (2^62) (2^62) 1 next := by
  refine ⟨⟨by decide, ⟨by decide, by decide⟩, by decide⟩, ⟨by decide, by decide⟩, by decide, ?_⟩
  apply AmortizedReserve.rejects_byte_overflow (candidate := 2^63)
  · decide
  · exact ⟨8, .byte, rfl⟩
  · decide

example : AmortizedReserve 0 (usizeMax - 1) usizeMax 1 usizeMax :=
  zst_amortized_reserve_iff.mpr ⟨by decide, rfl⟩

example : ¬ ∃ next, AmortizedReserve 0 usizeMax usizeMax 1 next := by
  rintro ⟨_, h⟩
  exact Nat.not_lt_of_ge (by decide) (zst_amortized_reserve_iff.mp h).1

example : Vec.push (⟨[3], by decide⟩ : Vec Nat) 4 = .ok ⟨[3, 4], by decide⟩ := rfl

example : Vec.extend_from_slice (α := Std.U8) core.clone.CloneU8
    ⟨[⟨3, by decide⟩], by decide⟩ ⟨[⟨4, by decide⟩], by decide⟩ =
      .ok ⟨[⟨3, by decide⟩, ⟨4, by decide⟩], by decide⟩ := rfl

end Aeneas.Bounded.Capacity
