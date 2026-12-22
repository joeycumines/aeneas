module
public import Aeneas.Bounded.Collections

@[expose] public section
namespace Aeneas.Bounded

structure Array (α : Type u) (n : Std.Usize) where
  val : List α
  len : val.length = n.val

def Array.make (n : Std.Usize) (xs : List α) (h : xs.length = n.val := by rfl) :
    Array α n := ⟨xs, h⟩

def Std.Array.empty (α : Type u) : Array α ⟨0, by decide⟩ := ⟨[], rfl⟩

def Array.to_slice {n : Std.Usize} (a : Array α n) : Slice α :=
  ⟨a.val, a.len.symm ▸ n.bound⟩

theorem Array.to_slice_length {n : Std.Usize} (a : Array α n) :
    a.to_slice.len = n := by
  obtain ⟨n, hn⟩ := n
  obtain ⟨xs, h⟩ := a
  change xs.length = n at h
  subst n
  rfl

end Aeneas.Bounded
