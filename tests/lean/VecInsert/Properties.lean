module
public import VecInsert.VecInsert
public section

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)

namespace vec_insert

theorem insert_at_spec {T : Type _} (v : Vec T) (i : Usize) (x : T)
    (hbound : i.val ≤ v.length) (hsize : v.length < Usize.max) :
    insert_at v i x ⦃ (nv : Vec T) =>
      nv.val = v.val.insertIdx i x ∧ nv.length = v.length + 1 ⦄ := by
  unfold insert_at
  step*

theorem insert_at_out_of_bounds_iff {T : Type _} (v : Vec T) (i : Usize) (x : T) :
    insert_at v i x = .fail .arrayOutOfBounds ↔ v.length < i.val :=
  Vec.insert_out_of_bounds_iff v i x

theorem insert_at_maximum_size_exceeded_iff {T : Type _} (v : Vec T) (i : Usize) (x : T) :
    insert_at v i x = .fail .maximumSizeExceeded ↔ v.length = Usize.max :=
  Vec.insert_maximum_size_exceeded_iff v i x

theorem insert_at_one_below_max_spec {T : Type _} (v : Vec T) (x : T)
    (hsize : v.length + 1 = Usize.max) :
    insert_at v v.len x ⦃ (nv : Vec T) =>
      nv.val = v.val ++ [x] ∧ nv.length = Usize.max ⦄ := by
  have hroom : v.length < Usize.max := by
    rw [← hsize]
    exact Nat.lt_succ_self _
  apply WP.spec_mono (insert_at_spec v v.len x (by simp) hroom)
  intro nv hv
  simpa [hsize] using hv

@[local step]
theorem insert_middle_spec :
    insert_middle ⦃ (v : Vec Char) => v.val = ['a', 'd', 'b', 'c'] ⦄ := by
  unfold insert_middle alloc.vec.FromVecArray.from
  step*
  simp [*]

theorem insert_end_spec :
    insert_end ⦃ (v : Vec Char) => v.val = ['a', 'd', 'b', 'c', 'e'] ⦄ := by
  unfold insert_end
  step*
  · simp [*]
  · simp [*]
    scalar_tac
  · simp [*]

theorem insert_empty_spec :
    insert_empty ⦃ (v : Vec U8) => v.val = [7#u8] ⦄ := by
  unfold insert_empty
  step*
  simp [*]

-- The generated single-call functions compute the entire result by reduction.
example : insert_empty = .ok (Vec.from [7#u8] (by simp; scalar_tac)) := rfl

example :
    insert_at (Vec.from ['a', 'b', 'c'] (by simp; scalar_tac)) 1#usize 'd' =
      .ok (Vec.from ['a', 'd', 'b', 'c'] (by simp; scalar_tac)) := rfl

example :
    insert_at (Vec.from ['a', 'd', 'b', 'c'] (by simp; scalar_tac)) 4#usize 'e' =
      .ok (Vec.from ['a', 'd', 'b', 'c', 'e'] (by simp; scalar_tac)) := rfl

example :
    insert_at (Vec.from [7#u8] (by simp; scalar_tac)) 2#usize 8#u8 =
      .fail .arrayOutOfBounds := rfl

end vec_insert
