module
public import Aeneas.Bounded

/-!
`core/src/slice/mod.rs:2620–2625`, `core/src/slice/cmp.rs:351–407`
at 739adecd4. For user equality, `iter().any(|y| *y == *self)` observes
the first result other than false. For `u32` and `usize`, each chunk
is reduced with boolean OR of total primitive comparisons; the scalar
remainder uses `any`. `chunks` below allows any such partition.
-/
public section
namespace Aeneas.Bounded
namespace Membership

inductive Reading (cmp : core.cmp.PartialEq α α) (needle : α) :
    List α → Result Bool → Prop where
  | empty : Reading cmp needle [] (.ok false)
  | next : cmp.eq y needle = .ok false → Reading cmp needle ys r →
      Reading cmp needle (y :: ys) r
  | stop : cmp.eq y needle = r → r ≠ .ok false → Reading cmp needle (y :: ys) r

theorem exact_result (cmp : core.cmp.PartialEq α α) (xs : Slice α) (needle : α)
    (r : Result Bool) :
    core.slice.Slice.contains cmp xs needle = r ↔ Reading cmp needle xs.val r := by
  unfold core.slice.Slice.contains
  generalize xs.val = ys
  constructor
  · rintro rfl
    induction ys with
    | nil => exact .empty
    | cons y ys ih =>
      rw [core.slice.containsFrom]
      cases eq : cmp.eq y needle with
      | ok b =>
        cases b
        · exact .next eq ih
        · exact .stop eq (by intro h; cases h)
      | fail _ | exhausted => exact .stop eq (by intro h; cases h)
  · intro h
    induction h with
    | empty => rfl
    | next no _ ih => rw [core.slice.containsFrom,no]; exact ih
    | @stop y answer _ eq done =>
      rw [core.slice.containsFrom,eq]
      cases answer with
      | ok b => cases b <;> first | contradiction | rfl
      | fail _ | exhausted => rfl

theorem total (cmp : core.cmp.PartialEq α α) (xs : Slice α) (needle : α)
    (P : α → Prop) (law : ∀ y ∈ xs.val, ∃ b, cmp.eq y needle = .ok b ∧ (b = true ↔ P y)) :
    ∃ b, core.slice.Slice.contains cmp xs needle = .ok b ∧ (b = true ↔ ∃ y ∈ xs.val, P y) := by
  simp only [exact_result]
  generalize xs.val = ys at *
  induction ys with
  | nil => exact ⟨false,.empty,by simp⟩
  | cons y ys ih =>
    obtain ⟨b,e,h⟩ := law y List.mem_cons_self
    cases b with
    | true => exact ⟨true,.stop e (by decide),by simp [← h]⟩
    | false =>
      obtain ⟨r,read,hr⟩ := ih (fun a ha => law a (List.mem_cons_of_mem _ ha))
      exact ⟨r,.next e read,by simp [hr,← h]⟩

theorem contains [DecidableEq α] (cmp : core.cmp.PartialEq α α)
    (law : ∀ x y, cmp.eq x y = .ok (decide (x = y))) (xs : Slice α) (needle : α) :
    core.slice.Slice.contains cmp xs needle = .ok (decide (needle ∈ xs.val)) := by
  obtain ⟨b,e,h⟩ := total cmp xs needle (· = needle) fun x _ => ⟨_,law x needle,by simp⟩
  rw [e]
  have : b = true ↔ needle ∈ xs.val := by simpa using h
  cases b <;> simp [← this]

theorem chunks (blocks : List (List α)) (tail : List α) (x : α) :
    x ∈ blocks.flatten ++ tail ↔ (∃ block ∈ blocks, x ∈ block) ∨ x ∈ tail := by
  simp [List.mem_flatten]

theorem usize (xs : Slice Std.Usize) (i : Std.Usize) :
    core.slice.Slice.contains core.cmp.PartialEqUsize xs i = .ok (decide (i ∈ xs.val)) :=
  contains _ (fun _ _ => rfl) _ _

theorem u32 (xs : Slice Std.U32) (i : Std.U32) :
    core.slice.Slice.contains core.cmp.PartialEqU32 xs i = .ok (decide (i ∈ xs.val)) :=
  contains _ (fun _ _ => rfl) _ _

private def test : core.cmp.PartialEq Nat Nat :=
  { eq := fun y needle => if y = 0 then .fail .panic else .ok (decide (y < needle)) }

example : core.slice.Slice.contains test ⟨[1,0],by decide⟩ 2 = .ok true := rfl
example : core.slice.Slice.contains test ⟨[2,0,1],by decide⟩ 2 = .fail .panic := rfl
end Membership
end Aeneas.Bounded
