module
public import BoundedStrings.BoundedStrings
public import Aeneas.Bounded.StringLaws
public import Aeneas.Bounded.Membership

public section
open Aeneas.Bounded
namespace bounded_strings

theorem default_result (d : core.default.Default α) : blank d = d.default := rfl

example : blank Labels.Insts.CoreDefaultDefault = .ok ⟨[],by decide⟩ := rfl

theorem label_present (labels : Slice Label) (item : Label) :
    ∃ b, has_label labels item = .ok b ∧
      (b = true ↔ ∃ x ∈ labels.val, (Str.bytes x).val = (Str.bytes item).val) := by
  apply Membership.total Label.Insts.CoreCmpPartialEqLabel
  intro y _
  exact ⟨_,rfl,by simpa [Str.eq] using (Str.eq_iff y item)⟩

theorem indices_present (rows : Slice Std.Usize) (tags : Slice Std.U32) :
    has_indices rows tags =
      .ok (decide ((⟨256,by decide⟩ : Std.Usize) ∈ rows.val ∧ (⟨1,by decide⟩ : Std.U32) ∈ tags.val)) := by
  simp only [has_indices,Membership.usize,Membership.u32,bind_ok]
  split <;> simp_all

example : has_label ⟨[Str.ofBytes [98],Str.ofBytes [97]],by decide⟩ (Str.ofBytes [97]) = .ok true := rfl
example : has_indices ⟨[⟨256,by decide⟩],by decide⟩ ⟨[],by decide⟩ = .ok false := rfl

theorem parse (s : Str) : Label.Insts.CoreStrTraitsFromStrProblem.from_str s =
    .ok (if s.bytes.val = [] then .Err .Empty else .Ok s) := by
  simp [Label.Insts.CoreStrTraitsFromStrProblem.from_str, core.str.Str.is_empty,
    alloc.vec.Vec.is_empty, alloc.string.String.from_str]
  split <;> rfl

theorem decoded (xs : Slice Std.U8) (valid : Utf8Valid xs.val) :
    Label.decode xs = .ok (if xs.val = [] then .Err .Empty else .Ok ⟨xs⟩) := by
  have ok : alloc.string.String.from_utf8 xs = .ok (.Ok ⟨xs⟩) :=
    alloc.string.String.from_utf8_ok_iff.mpr ⟨rfl, valid⟩
  rw [Label.decode, ok]
  exact parse ⟨xs⟩

theorem refused (xs : Slice Std.U8) (invalid : ¬ Utf8Valid xs.val) :
    Label.decode xs = .ok (.Err .Encoding) := by
  obtain ⟨r, ret⟩ := alloc.string.String.from_utf8_total xs
  cases r with
  | Ok _ => exact (invalid (alloc.string.String.from_utf8_ok_iff.mp ret).2).elim
  | Err _ => rw [Label.decode, ret]; rfl

theorem label_views (s : Str) :
    Label.as_str s = .ok s ∧ Label.bytes s = .ok s.bytes ∧
      Label.into_bytes s = .ok s.bytes := ⟨rfl, rfl, rfl⟩

theorem label_matches (s t : Str) :
    Label.matches s t = .ok true ↔ s.bytes.val = t.bytes.val := Str.eq_iff s t

theorem joined (s t : Str) (out : Str)
    (bytes : out.bytes.val = s.bytes.val ++ ⟨47, by decide⟩ :: t.bytes.val) :
    Label.join s t = .ok out := by
  have room := out.bytes.bound
  rw [bytes, List.length_append, List.length_cons] at room
  let slash := Str.ofBytes [47]
  let middle : Str := ⟨⟨s.bytes.val ++ [⟨47, by decide⟩], by
    rw [List.length_append, List.length_singleton]; omega⟩⟩
  let start : Str := ⟨alloc.vec.Vec.new Std.U8⟩
  have a : alloc.string.String.push_str start s = .ok s :=
    alloc.string.String.push_str_ok_iff.mpr rfl
  have b : alloc.string.String.push_str s slash = .ok middle :=
    alloc.string.String.push_str_ok_iff.mpr rfl
  have c : alloc.string.String.push_str middle t = .ok out :=
    alloc.string.String.push_str_ok_iff.mpr (by simp [middle, bytes])
  unfold Label.join
  change (alloc.string.String.push_str start s >>= _) = _
  rw [a, bind_ok, b, bind_ok, c]
  rfl

theorem copied (s : Str) : «repeat» s = .ok ⟨[s], by change 1 < UScalarTy.Usize.size; decide⟩ := rfl

theorem check_exact (frame : Frame) (labels : Slice Label) :
    check frame labels =
      .ok (if frame.name.bytes.val ∈ labels.val.map (fun s => (Str.bytes s).val)
        then some frame.body.len else none) := by
  change check_loop ⟨labels.val⟩ frame.name frame.body = _
  induction labels.val with
  | nil => rfl
  | cons s xs ih =>
    unfold check_loop loop
    change iterate _ (xs.length + 1 + 1) _ = _
    rw [iterate]
    by_cases h : (Str.bytes s).val = frame.name.bytes.val
    · have step : check_loop.body frame.name frame.body ⟨s :: xs⟩ =
          .ok (.done (some frame.body.len)) := by
        simp [check_loop.body, Label.as_str, alloc.string.String.deref, alloc.string.String.as_str,
          (Str.eq_iff _ _).mpr h]
      simp [step, h]
    · have no : Str.eq s frame.name = .ok false := by simp [Str.eq, h]
      have step : check_loop.body frame.name frame.body ⟨s :: xs⟩ =
          .ok (.cont ⟨xs⟩) := by
        simp [check_loop.body, Label.as_str, alloc.string.String.deref, alloc.string.String.as_str, no]
      simp only [step, List.map_cons, List.mem_cons, Ne.symm h, false_or]
      exact ih

example : Label.decode (Str.ofBytes [240, 159, 146, 150]).bytes =
    .ok (.Ok (Str.ofBytes [240, 159, 146, 150])) := rfl
example : Label.decode (Str.ofBytes [0, 159, 146, 150]).bytes = .ok (.Err .Encoding) := rfl
example : Label.decode (Str.ofBytes [237, 160, 128]).bytes = .ok (.Err .Encoding) := rfl
example : Label.decode (Str.ofBytes []).bytes = .ok (.Err .Empty) := rfl
example : alloc.string.String.from_utf8 (Str.ofBytes [97, 240, 144]).bytes =
    .ok (.Err ⟨(Str.ofBytes [97, 240, 144]).bytes, ⟨1, none⟩⟩) := rfl
example : alloc.string.String.from_utf8 (Str.ofBytes [97, 240, 144, 32]).bytes =
    .ok (.Err ⟨(Str.ofBytes [97, 240, 144, 32]).bytes, ⟨1, some 2⟩⟩) := rfl
example : Label.join (Str.ofBytes [97]) (Str.ofBytes [195, 169]) =
    .ok (Str.ofBytes [97, 47, 195, 169]) := rfl
example : check ⟨Str.ofBytes [97, 47, 195, 169], (Str.ofBytes [1,2,3,4]).bytes⟩
    ⟨[Str.ofBytes [98], Str.ofBytes [97, 47, 195, 169]], by decide⟩ =
    .ok (some ⟨4, by decide⟩) := rfl
example : Problem.Insts.CoreErrorError.fmtDisplayInst.fmt .Empty ⟨[.Err ()], []⟩ =
    .ok (.Err (), ⟨[], [Str.ofBytes [101,109,112,116,121]]⟩) := rfl
end bounded_strings
