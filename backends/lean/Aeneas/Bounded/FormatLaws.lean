module
public import Aeneas.Bounded.Format

/-!
# String views and formatter calls

Rust paths are relative to `library/` at rustc
`739adecd444342128b4ef32cbbd8352856cb1651` (nightly-2026-11-25,
`aarch64-apple-darwin`). These laws concern the Lean model. The source
correspondence requires live Rust borrows with valid layout and UTF-8.
The model's `usize` bound does not establish the Rust slice layout bound
of `isize::MAX` bytes. `Str.ofBytes` constructs a Lean fixture from raw bytes
without checking UTF-8.

* `core/src/str/mod.rs:377–399,515–518` and `core/src/num/mod.rs:1236–1238`:
  `as_bytes` is a borrowed view of the same bytes and length. An interior
  boundary has a non-continuation byte. Zero and the end are boundaries;
  an index past the end is not. The code-unit relation below gives the UTF-8
  ranges from `core/src/str/validations.rs:164–215`.
* `core/src/fmt/mod.rs:2669–2677` takes the `RangeFrom` borrow
  (`core/src/str/mod.rs:636`, `core/src/str/traits.rs:491–518`). A bad index
  makes the first `unwrap` panic (`core/src/option.rs:1013`), before dispatching
  a write. The model does not describe panic hooks, unwinding or abort.
* `split_str_by_space` (`core/src/fmt/mod.rs:2831–2837`) splits the borrowed
  byte view on byte 32 and casts the resulting borrowed slice back to `str`
  (`core/src/str/converts.rs:178`). A fresh `Split` always yields a first
  slice, even on empty input or a leading separator
  (`core/src/slice/iter.rs:410–414,460–477,522–528`), so the second `unwrap`
  cannot panic. `position` visits bytes in order, with `idx < len` on
  each visit (`core/src/slice/iter/macros.rs:372–387`), so `idx + 1 ≤ len`.
  The first field stays valid UTF-8. The suffix and field borrow existing
  storage without allocating, copying or replacing bytes. Lean list equality
  gives the exact contents; it does not encode addresses or aliasing.
* `Formatter::write_str` calls `self.buf.write_str(data)` once and returns
  its reply unchanged (`core/src/fmt/mod.rs:2166–2168`). There is no padding,
  retry or filtering, including for empty writes. The caller supplies the
  sink's replies; success after the scripted replies run out is a model
  convention. The trace records attempted calls, including failures. It
  does not model how much the sink actually wrote on error, sink allocation,
  sink state beyond the reply/trace abstraction, or a sink panic or divergence.

Pinned tests inspected: `alloctests/tests/str.rs::test_is_char_boundary`,
`test_as_bytes`, `test_is_utf8`; `alloctests/tests/slice.rs::test_split_iterator`;
`coretests/tests/fmt/mod.rs::test_default_write_impls`. The last exercises
default write methods via a successful sink; it does not check error traces.
-/

public section
namespace Aeneas.Bounded

@[simp] theorem Str.ofBytes_val (xs : List Nat) (len : xs.length < UScalarTy.Usize.size)
    (valid : ∀ x ∈ xs, x < 256) :
    (Str.ofBytes xs len valid).bytes.val.map UScalar.val = xs := by
  change (xs.attach.map _).map UScalar.val = xs
  rw [List.map_map]
  exact List.attach_map_subtype_val xs

@[simp] theorem core.str.Str.as_bytes_eq_ok (s : Str) :
    core.str.Str.as_bytes s = .ok s.bytes := rfl

@[expose] def Utf8Continuation (b : Std.U8) : Prop := 128 ≤ b.val ∧ b.val < 192

/-- The code units encoding one UTF-8 scalar. The lead and second byte ranges
exclude overlong encodings, surrogates and values above U+10FFFF. -/
inductive Utf8ScalarBytes : List Std.U8 → Prop where
  | ascii {a : Std.U8} (ha : a.val < 128) : Utf8ScalarBytes [a]
  | two {a b : Std.U8} (ha : 0xC2 ≤ a.val ∧ a.val < 0xE0)
      (hb : Utf8Continuation b) : Utf8ScalarBytes [a, b]
  | three {a b c : Std.U8} (ha : 0xE0 ≤ a.val ∧ a.val < 0xF0)
      (hb : Utf8Continuation b) (notOverlong : a.val = 0xE0 → 0xA0 ≤ b.val)
      (notSurrogate : a.val = 0xED → b.val < 0xA0)
      (hc : Utf8Continuation c) : Utf8ScalarBytes [a, b, c]
  | four {a b c d : Std.U8} (ha : 0xF0 ≤ a.val ∧ a.val ≤ 0xF4)
      (hb : Utf8Continuation b) (notOverlong : a.val = 0xF0 → 0x90 ≤ b.val)
      (inRange : a.val = 0xF4 → b.val < 0x90)
      (hc : Utf8Continuation c) (hd : Utf8Continuation d) : Utf8ScalarBytes [a, b, c, d]

/-- A concatenation of complete UTF-8 scalar encodings. -/
inductive Utf8Valid : List Std.U8 → Prop where
  | nil : Utf8Valid []
  | cons {unit rest : List Std.U8} (head : Utf8ScalarBytes unit) (tail : Utf8Valid rest) :
      Utf8Valid (unit ++ rest)

/-- A byte index splitting the string into two sequences of whole scalars. -/
@[expose] def Utf8Boundary (bytes : List Std.U8) (index : Nat) : Prop :=
  index ≤ bytes.length ∧ Utf8Valid (bytes.take index) ∧ Utf8Valid (bytes.drop index)

theorem Utf8Valid.of_ascii {bytes : List Std.U8} (h : ∀ b ∈ bytes, b.val < 128) :
    Utf8Valid bytes := by
  induction bytes with
  | nil => exact .nil
  | cons b bs ih =>
    exact .cons (.ascii (h b List.mem_cons_self)) (ih fun x hx => h x (List.mem_cons_of_mem b hx))

private abbrev continuationByte (b : Std.U8) : Bool := 128 ≤ b.val && b.val < 192

private theorem continuationByte_eq_true {b : Std.U8} :
    continuationByte b = true ↔ Utf8Continuation b := by
  simp [continuationByte, Utf8Continuation]

private theorem Utf8Valid.head_not_continuation {bytes : List Std.U8}
    (h : Utf8Valid bytes) : bytes.head?.any continuationByte = false := by
  cases h
  · rfl
  · rename_i unit rest hu _
    cases hu
    · rename_i a ha
      simp [continuationByte, Nat.not_le_of_gt ha]
    · rename_i a b ha _
      simp [continuationByte, Nat.not_lt_of_ge (Nat.le_trans (by decide : 192 ≤ 0xC2) ha.1)]
    · rename_i a b c ha _ _ _ _
      simp [continuationByte, Nat.not_lt_of_ge (Nat.le_trans (by decide : 192 ≤ 0xE0) ha.1)]
    · rename_i a b c d ha _ _ _ _ _
      simp [continuationByte, Nat.not_lt_of_ge (Nat.le_trans (by decide : 192 ≤ 0xF0) ha.1)]

private theorem Utf8ScalarBytes.tail_continuation {unit : List Std.U8}
    (h : Utf8ScalarBytes unit) : ∀ b ∈ unit.tail, Utf8Continuation b := by
  cases h
  · simp
  · simp [*]
  · simp [*]
  · simp [*]

theorem Utf8Boundary.of_append {pre suffix : List Std.U8}
    (hp : Utf8Valid pre) (hs : Utf8Valid suffix) :
    Utf8Boundary (pre ++ suffix) pre.length := by
  exact ⟨by simp, by simpa [List.take_append_length], by simpa [List.drop_append_length]⟩

/-- A valid byte sequence admits a decomposition at exactly the byte offsets
accepted by the range check (including the empty suffix at its length). -/
theorem Utf8Valid.boundary_iff {bytes : List Std.U8} (h : Utf8Valid bytes) (index : Nat) :
    Utf8Boundary bytes index ↔
      index ≤ bytes.length ∧
        (bytes.drop index).head?.any (fun b => 128 ≤ b.val && b.val < 192) = false := by
  constructor
  · exact fun hb => ⟨hb.1, hb.2.2.head_not_continuation⟩
  · rintro ⟨hlen, hhead⟩
    rw [List.head?_drop] at hhead
    induction h generalizing index
    · have : index = 0 := Nat.le_zero.mp hlen
      subst index
      exact Utf8Boundary.of_append .nil .nil
    · rename_i unit rest hu hr ih
      by_cases hz : index = 0
      · subst index
        exact Utf8Boundary.of_append .nil (.cons hu hr)
      by_cases hins : index < unit.length
      · rw [List.getElem?_append_left hins, List.getElem?_eq_getElem hins] at hhead
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        have ht : unit.tail[i]? = some unit[i + 1] := by
          rw [List.getElem?_tail, List.getElem?_eq_getElem hins]
        have hb := hu.tail_continuation _ (List.mem_of_getElem? ht)
        simp [Option.any, continuationByte_eq_true.mpr hb] at hhead
      · have hafter : unit.length ≤ index := Nat.le_of_not_gt hins
        rw [List.getElem?_append_right hafter] at hhead
        have hrest : index - unit.length ≤ rest.length := by
          apply Nat.sub_le_of_le_add
          simpa [List.length_append, Nat.add_comm] using hlen
        have hb := ih (index - unit.length) hrest hhead
        have hsplit := Utf8Boundary.of_append (Utf8Valid.cons hu hb.2.1) hb.2.2
        rw [List.length_append, List.length_take, Nat.min_eq_left hrest,
          Nat.add_sub_of_le hafter, List.append_assoc, List.take_append_drop] at hsplit
        exact hsplit

/-- The entire suffix if it contains no ASCII space, or precisely the bytes
before its first ASCII space. The first field may be empty. -/
@[expose] def FirstSpaceField (bytes field : List Std.U8) : Prop :=
  ∃ rest, bytes = field ++ rest ∧ (∀ b ∈ field, b.val ≠ 32) ∧
    (∀ b, rest.head? = some b → b.val = 32)

private abbrev notSpace (b : Std.U8) : Bool := b.val != 32

theorem FirstSpaceField.iff_takeWhile {bytes field : List Std.U8} :
    FirstSpaceField bytes field ↔ bytes.takeWhile (fun b => b.val != 32) = field := by
  constructor
  · rintro ⟨rest, rfl, hfield, hrest⟩
    rw [List.takeWhile_append_of_pos (p := notSpace) (fun b hb => by simpa using hfield b hb)]
    cases rest
    · simp
    · rename_i b rest
      have hb := hrest b rfl
      simp [notSpace, hb]
  · rintro rfl
    refine ⟨bytes.dropWhile notSpace, List.takeWhile_append_dropWhile.symm, ?_, ?_⟩
    · have hall := List.all_eq_true.mp (List.all_takeWhile (l := bytes) (p := notSpace))
      intro b hb
      simpa using hall b hb
    · intro b hb
      have hn := List.head?_dropWhile_not notSpace bytes
      simpa [hb, notSpace] using hn

theorem FirstSpaceField.valid {bytes field : List Std.U8}
    (h : FirstSpaceField bytes field) (valid : Utf8Valid bytes) : Utf8Valid field := by
  obtain ⟨rest, rfl, _, hrest⟩ := h
  have hhead : rest.head?.any continuationByte = false := by
    cases rest
    · rfl
    · rename_i b rest
      have hb := hrest b rfl
      simp [continuationByte, hb]
  have hb := (valid.boundary_iff field.length).mpr ⟨by simp, by
    simpa [List.drop_append_length] using hhead⟩
  simpa [List.take_append_length] using hb.2.1

namespace core.fmt.Formatter

@[simp] theorem write_str_eq_ok (f : Formatter) (s : Str) :
    f.write_str s = .ok (f.replies.headD (.Ok ()), ⟨f.replies.tail, f.calls ++ [s]⟩) := rfl

@[simp] theorem write_str_no_replies (calls : List Str) (s : Str) :
    write_str ⟨[], calls⟩ s = .ok (.Ok (), ⟨[], calls ++ [s]⟩) := rfl

@[simp] theorem write_str_with_reply (reply : Response) (replies : List Response)
    (calls : List Str) (s : Str) :
    write_str ⟨reply :: replies, calls⟩ s = .ok (reply, ⟨replies, calls ++ [s]⟩) := rfl

private theorem debug_bad_index_iff (s : Str) (valid : Utf8Valid s.bytes.val) (i : Std.Usize) :
    (decide (i.val > s.bytes.val.length) ||
        (s.bytes.val.drop i.val).head?.any continuationByte) = true ↔
      ¬ Utf8Boundary s.bytes.val i.val := by
  rw [valid.boundary_iff]
  by_cases h : i.val ≤ s.bytes.val.length
  · simp [h, Nat.not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

/-- The full result, including the attempted write and updated reply queue.
An invalid offset has no sink call; a sink error is an ordinary inner reply. -/
theorem debug_c_like_enum_write_str_spec (f : Formatter) (s : Str)
    (valid : Utf8Valid s.bytes.val) (i : Std.Usize) :
    (¬ Utf8Boundary s.bytes.val i.val ∧ f.debug_c_like_enum_write_str s i = .fail .panic) ∨
      (Utf8Boundary s.bytes.val i.val ∧ ∃ field : Str,
        FirstSpaceField (s.bytes.val.drop i.val) field.bytes.val ∧ Utf8Valid field.bytes.val ∧
        f.debug_c_like_enum_write_str s i =
          .ok (f.replies.headD (.Ok ()), ⟨f.replies.tail, f.calls ++ [field]⟩)) := by
  by_cases bad : (decide (i.val > s.bytes.val.length) ||
      (s.bytes.val.drop i.val).head?.any continuationByte) = true
  · exact Or.inl ⟨(debug_bad_index_iff s valid i).mp bad, by
      simp only [debug_c_like_enum_write_str, bad, ite_true]⟩
  · have hchecks := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr bad)
    have hb := (valid.boundary_iff i.val).mpr
      ⟨Nat.le_of_not_gt (of_decide_eq_false hchecks.1), hchecks.2⟩
    let rest := s.bytes.val.drop i.val
    let token := rest.takeWhile notSpace
    have hlen : token.length < UScalarTy.Usize.size :=
      Nat.lt_of_le_of_lt (List.takeWhile_prefix _).length_le
        (Nat.lt_of_le_of_lt (by simp [rest, Nat.sub_le]) s.bytes.bound)
    have hf : FirstSpaceField rest token := FirstSpaceField.iff_takeWhile.mpr rfl
    exact Or.inr ⟨hb, ⟨⟨token, hlen⟩⟩, hf, hf.valid hb.2.2, by
      simp only [debug_c_like_enum_write_str, bad, write_str_eq_ok]
      rfl⟩

theorem debug_c_like_enum_write_str_eq_panic_iff (f : Formatter) (s : Str)
    (valid : Utf8Valid s.bytes.val) (i : Std.Usize) :
    f.debug_c_like_enum_write_str s i = .fail .panic ↔ ¬ Utf8Boundary s.bytes.val i.val := by
  rcases debug_c_like_enum_write_str_spec f s valid i with ⟨h, he⟩ | ⟨h, _, _, _, he⟩
  · exact ⟨fun _ => h, fun _ => he⟩
  · simp [he, h]

theorem debug_c_like_enum_write_str_of_field (f : Formatter) (s field : Str)
    (valid : Utf8Valid s.bytes.val) (i : Std.Usize)
    (hb : Utf8Boundary s.bytes.val i.val)
    (hf : FirstSpaceField (s.bytes.val.drop i.val) field.bytes.val) :
    f.debug_c_like_enum_write_str s i = f.write_str field := by
  rcases debug_c_like_enum_write_str_spec f s valid i with ⟨bad, _⟩ | ⟨_, actual, ha, _, he⟩
  · exact (bad hb).elim
  · have hbytes := (FirstSpaceField.iff_takeWhile.mp ha).symm.trans
      (FirstSpaceField.iff_takeWhile.mp hf)
    have heq : actual = field := by
      rcases actual with ⟨⟨actualBytes, _⟩⟩
      rcases field with ⟨⟨fieldBytes, _⟩⟩
      change actualBytes = fieldBytes at hbytes
      cases hbytes
      congr 2; apply Subsingleton.elim
    rw [he, heq, write_str_eq_ok]

theorem debug_c_like_enum_write_str_eq_ok_iff (f : Formatter) (s : Str)
    (valid : Utf8Valid s.bytes.val) (i : Std.Usize) (reply : Response) (next : Formatter) :
    f.debug_c_like_enum_write_str s i = .ok (reply, next) ↔
      Utf8Boundary s.bytes.val i.val ∧ ∃ field : Str,
        FirstSpaceField (s.bytes.val.drop i.val) field.bytes.val ∧
        reply = f.replies.headD (.Ok ()) ∧ next = ⟨f.replies.tail, f.calls ++ [field]⟩ := by
  constructor
  · intro h
    rcases debug_c_like_enum_write_str_spec f s valid i with ⟨_, he⟩ | ⟨hb, field, hf, _, he⟩
    · rw [he] at h
      cases h
    · rw [he] at h
      cases h
      exact ⟨hb, field, hf, rfl, rfl⟩
  · rintro ⟨hb, field, hf, rfl, rfl⟩
    rw [debug_c_like_enum_write_str_of_field f s field valid i hb hf, write_str_eq_ok]

/-- For concatenated ASCII variant names, an offset after the preceding bytes
writes exactly the designated name. The name ends at a space or the end. -/
theorem debug_c_like_enum_write_str_ascii_name (f : Formatter) (names name : Str)
    (i : Std.Usize) (pre suffix : List Std.U8)
    (ascii : ∀ b ∈ names.bytes.val, b.val < 128)
    (layout : names.bytes.val = pre ++ (name.bytes.val ++ suffix))
    (offset : i.val = pre.length)
    (noSpace : ∀ b ∈ name.bytes.val, b.val ≠ 32)
    (delimiter : ∀ b, suffix.head? = some b → b.val = 32) :
    f.debug_c_like_enum_write_str names i = f.write_str name := by
  have valid := Utf8Valid.of_ascii ascii
  have hrest : names.bytes.val.drop i.val = name.bytes.val ++ suffix := by
    rw [layout, offset, List.drop_append_length]
  apply debug_c_like_enum_write_str_of_field f names name valid i
  · rw [layout, offset]
    exact Utf8Boundary.of_append
      (.of_ascii fun b hb => ascii b (layout.symm ▸ List.mem_append_left _ hb))
      (.of_ascii fun b hb => ascii b (layout.symm ▸ List.mem_append_right pre hb))
  · exact ⟨suffix, hrest, noSpace, delimiter⟩

end core.fmt.Formatter

/- Closed checks compare the whole result and next state. The bytes C3 A9
encode `é`; C2 A0 is a non-breaking space, not the ASCII delimiter. -/
private theorem raw_bytes_reduce : (Str.ofBytes [128, 255, 0]).bytes.val =
    [⟨128, by decide⟩, ⟨255, by decide⟩, ⟨0, by decide⟩] := rfl

private theorem as_bytes_reduce : core.str.Str.as_bytes (Str.ofBytes [195, 169]) =
    .ok ⟨[⟨195, by decide⟩, ⟨169, by decide⟩], by decide⟩ := rfl

private theorem write_error_reduce :
    core.fmt.Formatter.write_str ⟨[.Err (), .Ok ()], [Str.ofBytes [65]]⟩
    (Str.ofBytes [66]) =
    .ok (.Err (), ⟨[.Ok ()], [Str.ofBytes [65], Str.ofBytes [66]]⟩) := rfl

private theorem empty_input_reduce :
    core.fmt.Formatter.debug_c_like_enum_write_str ⟨[], []⟩ (Str.ofBytes [])
    ⟨0, by decide⟩ = .ok (.Ok (), ⟨[], [Str.ofBytes []]⟩) := rfl

private theorem past_end_reduce :
    core.fmt.Formatter.debug_c_like_enum_write_str ⟨[], []⟩ (Str.ofBytes [])
    ⟨1, by decide⟩ = .fail .panic := rfl

private theorem leading_space_error_reduce :
    core.fmt.Formatter.debug_c_like_enum_write_str ⟨[.Err (), .Ok ()], []⟩
    (Str.ofBytes [195, 169, 32, 65]) ⟨2, by decide⟩ =
    .ok (.Err (), ⟨[.Ok ()], [Str.ofBytes []]⟩) := rfl

private theorem multibyte_field_reduce :
    core.fmt.Formatter.debug_c_like_enum_write_str ⟨[], [Str.ofBytes [66]]⟩
    (Str.ofBytes [65, 195, 169, 194, 160, 32, 66]) ⟨1, by decide⟩ =
    .ok (.Ok (), ⟨[], [Str.ofBytes [66], Str.ofBytes [195, 169, 194, 160]]⟩) := rfl

private theorem continuation_offset_reduce :
    core.fmt.Formatter.debug_c_like_enum_write_str ⟨[.Err ()], []⟩
    (Str.ofBytes [195, 169, 32, 65]) ⟨1, by decide⟩ = .fail .panic := rfl

private theorem end_offset_reduce :
    core.fmt.Formatter.debug_c_like_enum_write_str ⟨[], []⟩
    (Str.ofBytes [195, 169]) ⟨2, by decide⟩ =
    .ok (.Ok (), ⟨[], [Str.ofBytes []]⟩) := rfl

private theorem ascii_name_reduce :
    core.fmt.Formatter.debug_c_like_enum_write_str ⟨[], []⟩
    (Str.ofBytes [65, 32, 66]) ⟨2, by decide⟩ =
    .ok (.Ok (), ⟨[], [Str.ofBytes [66]]⟩) := rfl

end Aeneas.Bounded
