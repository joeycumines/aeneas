module
public import Aeneas.Bounded.String
public import Aeneas.Bounded.FormatLaws
public import Aeneas.Bounded.CollectionLaws

/-!
`alloc/src/string.rs` at 739adecd4: `from_utf8` (573) calls
`core/src/str/validations.rs` (145–225) and retains the original vector on
both exits. The word-at-a-time path skips only all-ASCII blocks. `first`
uses the same RFC 3629 byte classes, reporting the lead offset and the
number of bytes *before* the offending continuation, or no length for an
incomplete final scalar. The laws below use the scalar grammar from
`FormatLaws`, not a round trip through the implementation.

`String` has a single Vec field. Deref (2946) calls as_str (1081);
as_bytes (1489) borrows that vector, into_bytes (1063) moves it. Clone
(2433) and From<&str> (3355) copy it, not the allocation identity. The
derived equality (354) compares the vector. Mixed equality (2788–2814)
uses whole string slices; `core/src/str/traits.rs:29` compares bytes.
push_str (1130) is precisely extend_from_slice on those bytes. The
allocation and maximum live-layout premises are the same as for Vec<u8>.
-/
public section
namespace Aeneas.Bounded
namespace Utf8

private theorem second_spec (a b : Std.U8) :
    second a b = true ↔ Utf8Continuation b ∧
      (a.val = 0xe0 → 0xa0 ≤ b.val) ∧ (a.val = 0xed → b.val < 0xa0) ∧
      (a.val = 0xf0 → 0x90 ≤ b.val) ∧ (a.val = 0xf4 → b.val < 0x90) := by
  simp only [second, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
    cont, Utf8Continuation]
  omega

private theorem cont_spec (b : Std.U8) : cont b = true ↔ Utf8Continuation b := by
  simp [cont, Utf8Continuation]

theorem first_sound {a xs n rest} (h : first a xs = .ok (n, rest)) :
    ∃ unit, Utf8ScalarBytes unit ∧ unit.length = n ∧ a :: xs = unit ++ rest := by
  unfold first at h
  split at h
  · cases h
    exact ⟨_, .ascii ‹_›, rfl, rfl⟩
  split at h
  · contradiction
  rename_i lead
  simp only [Bool.or_eq_true, decide_eq_true_eq] at lead
  split at h
  · contradiction
  rename_i b ys
  split at h
  · contradiction
  rename_i hb
  simp only [Bool.not_eq_true', Bool.not_eq_false, second_spec, Utf8Continuation] at hb
  split at h
  · cases h
    exact ⟨_, .two (by omega) hb.1, rfl, rfl⟩
  split at h
  · contradiction
  rename_i c zs
  split at h
  · contradiction
  rename_i hc
  simp only [Bool.not_eq_true', Bool.not_eq_false, cont_spec] at hc
  split at h
  · cases h
    exact ⟨_, .three (by omega) hb.1 hb.2.1 hb.2.2.1 hc, rfl, rfl⟩
  split at h
  · contradiction
  split at h
  · rename_i hd
    cases h
    exact ⟨_, .four (by omega) hb.1 hb.2.2.2.1 hb.2.2.2.2 hc (cont_spec _ |>.mp hd), rfl, rfl⟩
  contradiction

theorem first_complete {a xs unit rest} (h : Utf8ScalarBytes unit)
    (eq : a :: xs = unit ++ rest) : first a xs = .ok (unit.length, rest) := by
  cases h <;> cases eq <;>
    simp only [first, List.append, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      second_spec, cont_spec, decide_eq_true_eq, Utf8Continuation] at * <;>
    (repeat' first | rfl | omega | split)

/-- An error starts immediately after complete scalars. The length points
past the valid prefix of the broken scalar, not past the offending byte. -/
inductive Broken : List Std.U8 → Option Nat → Prop where
  | lead {a : Std.U8} (h : 128 ≤ a.val ∧ (a.val < 194 ∨ 244 < a.val)) :
      Broken (a :: xs) (some 1)
  | need2 {a : Std.U8} (h : 194 ≤ a.val ∧ a.val ≤ 244) : Broken [a] none
  | bad2 {a b : Std.U8} (h : 194 ≤ a.val ∧ a.val ≤ 244)
      (bad : ¬ (Utf8Continuation b ∧ (a.val = 224 → 160 ≤ b.val) ∧
        (a.val = 237 → b.val < 160) ∧ (a.val = 240 → 144 ≤ b.val) ∧
        (a.val = 244 → b.val < 144))) : Broken (a :: b :: xs) (some 1)
  | need3 {a b : Std.U8} (h : 224 ≤ a.val ∧ a.val ≤ 244) (hb : second a b) :
      Broken [a,b] none
  | bad3 {a b c : Std.U8} (h : 224 ≤ a.val ∧ a.val ≤ 244) (hb : second a b)
      (bad : ¬ Utf8Continuation c) : Broken (a :: b :: c :: xs) (some 2)
  | need4 {a b c : Std.U8} (h : 240 ≤ a.val ∧ a.val ≤ 244) (hb : second a b)
      (hc : Utf8Continuation c) : Broken [a,b,c] none
  | bad4 {a b c d : Std.U8} (h : 240 ≤ a.val ∧ a.val ≤ 244) (hb : second a b)
      (hc : Utf8Continuation c) (bad : ¬ Utf8Continuation d) :
      Broken (a :: b :: c :: d :: xs) (some 3)

theorem first_error {a xs e} : first a xs = .error e ↔ Broken (a :: xs) e := by
  constructor
  · intro h
    unfold first at h
    split at h
    · contradiction
    split at h
    · rename_i bad
      cases h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at bad
      exact .lead (by omega)
    rename_i lead
    simp only [Bool.or_eq_true, decide_eq_true_eq] at lead
    split at h
    · cases h; exact .need2 (by omega)
    split at h
    · rename_i hb
      cases h
      exact .bad2 (by omega) (fun valid => by simp [(second_spec _ _).mpr valid] at hb)
    rename_i hb
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hb
    split at h
    · contradiction
    split at h
    · cases h; exact .need3 (by omega) hb
    split at h
    · rename_i hc
      cases h
      exact .bad3 (by omega) hb (fun valid => by simp [(cont_spec _).mpr valid] at hc)
    rename_i hc
    simp only [Bool.not_eq_true', Bool.not_eq_false, cont_spec] at hc
    split at h
    · contradiction
    split at h
    · cases h; exact .need4 (by omega) hb hc
    split at h
    · contradiction
    rename_i hd
    cases h
    exact .bad4 (by omega) hb hc (mt (cont_spec _).mpr hd)
  · intro h
    cases h <;>
      simp only [first, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        cont_spec, decide_eq_true_eq, second_spec, Utf8Continuation] at * <;>
      (repeat' first | rfl | contradiction | omega | split)

def FailureAt (offset : Nat) (xs : List Std.U8) (err : core.str.error.Utf8Error) : Prop :=
  ∃ pre bad, xs = pre ++ bad ∧ Utf8Valid pre ∧ err.valid_up_to = offset + pre.length ∧
    Broken bad err.error_len

private theorem first_cons {u : List Std.U8} (hu : Utf8ScalarBytes u) (rest : List Std.U8) :
    ∃ a xs, u ++ rest = a :: xs ∧ first a xs = .ok (u.length, rest) := by
  cases u with
  | nil => cases hu
  | cons a xs => exact ⟨a, xs ++ rest, rfl, first_complete hu rfl⟩

theorem scan_total {xs : List Std.U8} {fuel offset : Nat} (h : xs.length ≤ fuel) :
    (scan fuel offset xs = .ok none ∧ Utf8Valid xs) ∨
    ∃ err, scan fuel offset xs = .ok (some err) ∧ FailureAt offset xs err := by
  induction fuel generalizing xs offset with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst xs
    exact .inl ⟨rfl, .nil⟩
  | succ fuel ih =>
    cases xs with
    | nil => exact .inl ⟨rfl, .nil⟩
    | cons a xs =>
      rw [scan]
      cases h₁ : first a xs with
      | error len =>
        exact .inr ⟨⟨offset, len⟩, rfl, [], a :: xs, rfl, .nil, rfl, first_error.mp h₁⟩
      | ok pair =>
        obtain ⟨width, rest⟩ := pair
        obtain ⟨u, hu, rfl, eq⟩ := first_sound h₁
        have step : rest.length ≤ fuel := by
          rw [eq, List.length_append] at h
          have : 0 < u.length := by cases hu <;> simp
          omega
        rcases ih (offset := offset + u.length) step with ⟨ret, valid⟩ | ⟨e, ret, bad⟩
        · exact .inl ⟨ret, eq.symm ▸ Utf8Valid.cons hu valid⟩
        · obtain ⟨pre, tail, rfl, hp, he, ht⟩ := bad
          refine .inr ⟨e, ret, u ++ pre, tail, ?_, .cons hu hp, ?_, ht⟩
          · rw [eq, List.append_assoc]
          · rw [he, List.length_append, Nat.add_assoc]

theorem scan_complete {xs : List Std.U8} {fuel offset : Nat} (h : xs.length ≤ fuel)
    (valid : Utf8Valid xs) : scan fuel offset xs = .ok none := by
  induction valid generalizing fuel offset with
  | nil => cases fuel <;> rfl
  | @cons u rest hu _ ih =>
    obtain ⟨a, ys, eq, step⟩ := first_cons hu rest
    rw [eq] at h ⊢
    cases fuel with
    | zero => simp at h
    | succ n =>
      rw [scan, step]
      apply ih
      rw [← eq, List.length_append] at h
      have : 0 < u.length := by cases hu <;> simp
      omega

theorem scan_error {xs : List Std.U8} {fuel offset : Nat} {e : core.str.error.Utf8Error}
    (h : xs.length ≤ fuel) (err : FailureAt offset xs e) :
    scan fuel offset xs = .ok (some e) := by
  obtain ⟨pre, tail, rfl, hp, he, ht⟩ := err
  induction hp generalizing fuel offset with
  | nil =>
    cases tail with
    | nil => cases ht
    | cons a ys =>
      cases fuel with
      | zero => simp at h
      | succ n =>
        simp only [List.nil_append, scan, first_error.mpr ht]
        simp at he
        rw [← he]
  | @cons u rest hu _ ih =>
    obtain ⟨a, ys, eq, step⟩ := first_cons hu (rest ++ tail)
    rw [List.append_assoc, eq] at h ⊢
    cases fuel with
    | zero => simp at h
    | succ n =>
      rw [scan, step]
      apply ih
      · rw [← eq, List.length_append] at h
        have : 0 < u.length := by cases hu <;> simp
        omega
      · rw [he, List.length_append, Nat.add_assoc]
end Utf8

theorem core.str.converts.from_utf8_spec (bytes : Slice Std.U8) :
    (from_utf8 bytes = .ok (.Ok ⟨bytes⟩) ∧ Utf8Valid bytes.val) ∨
    ∃ err, from_utf8 bytes = .ok (.Err err) ∧ Utf8.FailureAt 0 bytes.val err := by
  unfold from_utf8
  rcases Utf8.scan_total (offset := 0) (show bytes.val.length ≤ bytes.len.val by simp) with
    ⟨ok, valid⟩ | ⟨e, bad, why⟩
  · exact .inl ⟨by rw [ok]; rfl, valid⟩
  · exact .inr ⟨e, by rw [bad]; rfl, why⟩

/-- `core/src/str/mod.rs:861` checks the byte index and character boundary
before borrowing either half. No byte need be copied or revalidated. -/
theorem core.str.Str.split_spec (s : Str) (i : Std.Usize) (valid : Utf8Valid s.bytes.val) :
    (Utf8Boundary s.bytes.val i.val ∧ ∃ l r, split_at s i = .ok (l, r) ∧
      l.bytes.val = s.bytes.val.take i.val ∧ r.bytes.val = s.bytes.val.drop i.val) ∨
    (¬ Utf8Boundary s.bytes.val i.val ∧ split_at s i = .fail .panic) := by
  rw [valid.boundary_iff]
  unfold split_at core.slice.Slice.split_at
  by_cases fit : i.val ≤ s.bytes.len.val
  · rw [dite_eq_left fit]
    rw [Slice.len_val] at fit
    simp only [Slice.window_val, suffix_eq_drop]
    split
    · rename_i bad
      exact .inr ⟨fun h => Bool.eq_false_iff.mp h.2 bad, rfl⟩
    · rename_i good
      exact .inl ⟨⟨fit, Bool.eq_false_iff.mpr good⟩, _, _, rfl, rfl, rfl⟩
  · rw [dite_eq_right fit]
    rw [Slice.len_val] at fit
    exact .inr ⟨fun h => fit h.1, rfl⟩

namespace alloc.string

theorem String.from_utf8_ok_iff {bs : alloc.vec.Vec Std.U8} {s : String} :
    String.from_utf8 bs = .ok (.Ok s) ↔ s.bytes = bs ∧ Utf8Valid bs.val := by
  unfold String.from_utf8
  rcases Utf8.scan_total (offset := 0) (show bs.val.length ≤ bs.len.val by simp) with
    ⟨ok, valid⟩ | ⟨e, err, _⟩
  · rw [ok]
    cases s
    simp [pure, valid, eq_comm]
  · rw [err]
    have invalid : ¬ Utf8Valid bs.val := fun h => by
      have := Utf8.scan_complete (offset := 0) (show bs.val.length ≤ bs.len.val by simp) h
      rw [err] at this
      cases this
    simp [pure, invalid]

theorem String.from_utf8_err_iff {bs : alloc.vec.Vec Std.U8} {e : FromUtf8Error} :
    String.from_utf8 bs = .ok (.Err e) ↔ e.bytes = bs ∧ Utf8.FailureAt 0 bs.val e.error := by
  have fits : bs.val.length ≤ bs.len.val := by simp
  unfold String.from_utf8
  constructor
  · intro h
    rcases Utf8.scan_total (offset := 0) fits with ⟨ok, _⟩ | ⟨err, bad, why⟩
    · rw [ok] at h; cases h
    · rw [bad] at h
      cases h
      exact ⟨rfl, why⟩
  · rintro ⟨rfl, why⟩
    rw [Utf8.scan_error fits why]
    rfl

theorem String.from_utf8_total (bs : alloc.vec.Vec Std.U8) :
    ∃ r, String.from_utf8 bs = .ok r := by
  rcases Utf8.scan_total (offset := 0) (show bs.val.length ≤ bs.len.val by simp) with
    ⟨_, valid⟩ | ⟨e, _, why⟩
  · exact ⟨_, String.from_utf8_ok_iff.mpr ⟨rfl, valid⟩⟩
  · exact ⟨.Err ⟨bs, e⟩, String.from_utf8_err_iff.mpr ⟨rfl, why⟩⟩

theorem String.push_str_ok_iff {s t out : String} :
    String.push_str s t = .ok out ↔ out.bytes.val = s.bytes.val ++ t.bytes.val := by
  cases out with
  | mk bytes =>
    unfold String.push_str
    have iff := @alloc.vec.Vec.extend_from_slice_eq_ok_iff _ core.clone.CloneU8 s.bytes bytes t.bytes
    constructor
    · intro h
      cases he : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 s.bytes t.bytes <;>
        rw [he] at h <;> cases h
      obtain ⟨_, ys, clones, eq⟩ := iff.mp he
      have copied := alloc.vec.cloneElements_eq_ok_iff.mpr clones
      have ident := (@alloc.vec.cloneElements_eq_self_iff _ core.clone.CloneU8 t.bytes.val).mpr
        (fun _ _ => rfl)
      rw [ident] at copied
      exact eq.trans (by rw [Result.ok.inj copied])
    · intro eq
      have fits := bytes.bound
      rw [eq, List.length_append] at fits
      rw [alloc.vec.Vec.extend_from_slice_of_identity (inst := core.clone.CloneU8)
        (fun _ _ => rfl) fits eq]
      rfl

theorem String.push_str_fail_iff {s t : String} {e : Error} :
    String.push_str s t = .fail e ↔
      UScalarTy.Usize.size ≤ s.bytes.val.length + t.bytes.val.length ∧
      e = .maximumSizeExceeded := by
  unfold String.push_str
  by_cases fits : s.bytes.val.length + t.bytes.val.length < UScalarTy.Usize.size
  · let out : alloc.vec.Vec Std.U8 := ⟨s.bytes.val ++ t.bytes.val, by simpa using fits⟩
    rw [alloc.vec.Vec.extend_from_slice_of_identity (inst := core.clone.CloneU8) (out := out)
      (fun _ _ => rfl) fits rfl]
    simp [Nat.not_le_of_lt fits]
  · rw [alloc.vec.Vec.extend_from_slice_eq_fail_iff.mpr (.inl ⟨Nat.le_of_not_gt fits, rfl⟩)]
    simp [Nat.le_of_not_gt fits, eq_comm]

theorem String.views (s : String) :
    String.as_str s = .ok s ∧ String.from_str s = .ok s ∧ String.clone s = .ok s ∧
    String.as_bytes s = .ok s.bytes ∧ String.into_bytes s = .ok s.bytes := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end alloc.string

theorem Str.eq_iff (s t : Str) : Str.eq s t = .ok true ↔ s.bytes.val = t.bytes.val := by
  simp [Str.eq]
  intro h
  rw [h]

end Aeneas.Bounded
