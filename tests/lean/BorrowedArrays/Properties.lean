module
public import BorrowedArrays.BorrowedArrays

public section
open Aeneas.Bounded
namespace borrowed_arrays

theorem array_bytes : array =
    .ok ⟨[⟨103, by decide⟩, ⟨101, by decide⟩, ⟨116, by decide⟩], rfl⟩ := rfl

theorem repeated_bytes : repeated =
    .ok ⟨[⟨48, by decide⟩, ⟨48, by decide⟩, ⟨48, by decide⟩], by decide⟩ := rfl

theorem zero_length : empty = .ok ⟨[], rfl⟩ := rfl

end borrowed_arrays
