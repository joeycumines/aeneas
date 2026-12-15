module
public import Aeneas.Bounded.Collections

/-!
`&str` is a borrow of UTF-8 bytes. As with a borrowed slice, a caller must
supply a representation of a valid Rust value. The formatter records calls
to the host sink, not a claim that the sink successfully wrote all the bytes.
-/
@[expose] public section
namespace Aeneas.Bounded

structure Str where
  bytes : Slice Std.U8

def Str.ofBytes (xs : List Nat) (len : xs.length < UScalarTy.Usize.size := by decide)
    (valid : ∀ x ∈ xs, x < 256 := by decide) : Str :=
  ⟨⟨xs.attach.map (fun x => ⟨x.val, valid _ x.property⟩), by simpa using len⟩⟩

def core.str.Str.as_bytes (s : Str) : Result (Slice Std.U8) := .ok s.bytes

abbrev core.fmt.Error := Unit
abbrev core.fmt.Response := core.result.Result Unit core.fmt.Error

structure core.fmt.Formatter where
  /-- Explicit sink responses; after the last one all writes succeed. -/
  replies : List core.fmt.Response
  /-- Arguments to `write_str`, including unsuccessful writes, in order. -/
  calls : List Str

structure core.fmt.Debug (α : Type u) where
  fmt : α → core.fmt.Formatter → Result (core.fmt.Response × core.fmt.Formatter)

def core.fmt.Formatter.write_str (f : core.fmt.Formatter) (s : Str) :
    Result (core.fmt.Response × core.fmt.Formatter) :=
  .ok (f.replies.headD (.Ok ()), ⟨f.replies.tail, f.calls ++ [s]⟩)

/-- For a valid UTF-8 input, a suffix exists precisely at the end or at
    a byte which is not a continuation. Splitting the suffix on ASCII space
    always yields a first field, possibly empty. -/
def core.fmt.Formatter.debug_c_like_enum_write_str (f : core.fmt.Formatter) (s : Str)
    (start : Std.Usize) : Result (core.fmt.Response × core.fmt.Formatter) :=
  let rest := s.bytes.val.drop start.val
  if start.val > s.bytes.val.length ||
      rest.head?.any (fun b => 128 ≤ b.val && b.val < 192) then
    .fail .panic
  else
    let token := rest.takeWhile (fun b => b.val != 32)
    have h : token.length < UScalarTy.Usize.size := by
      apply Nat.lt_of_le_of_lt (List.takeWhile_prefix _).length_le
      simp only [rest, List.length_drop]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.bytes.bound
    f.write_str ⟨⟨token, h⟩⟩

end Aeneas.Bounded
