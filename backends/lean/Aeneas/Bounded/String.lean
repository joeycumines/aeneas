module
public import Aeneas.Bounded.Format
public import Aeneas.Bounded.Slice

/-! UTF-8 strings in the bounded backend. Ownership of the buffer changes
on `from_utf8` and `into_bytes`, but the live bytes do not. In particular,
on failure Rust returns the original vector, not just a validity flag. -/
@[expose] public section
namespace Aeneas.Bounded

structure core.fmt.Display (α : Type u) where
  fmt : α → core.fmt.Formatter → Result (core.fmt.Response × core.fmt.Formatter)

structure core.error.Error (α : Type u) where
  fmtDebugInst : core.fmt.Debug α
  fmtDisplayInst : core.fmt.Display α

structure core.str.traits.FromStr (α : Type u) (ε : Type v) where
  from_str : Str → Result (core.result.Result α ε)

structure core.str.error.Utf8Error where
  valid_up_to : Nat
  error_len : Option Nat

namespace Utf8

def cont (x : Std.U8) : Bool := 128 ≤ x.val && x.val < 192

def second (a b : Std.U8) : Bool :=
  cont b && (a.val != 0xe0 || 0xa0 ≤ b.val) && (a.val != 0xed || b.val < 0xa0) &&
  (a.val != 0xf0 || 0x90 ≤ b.val) && (a.val != 0xf4 || b.val < 0x90)

/-- Read one scalar starting at `a`. `none` means the *remaining input*
is an incomplete but otherwise valid prefix. A non-continuation encountered
inside a sequence is never counted in the length to discard. -/
def first (a : Std.U8) (xs : List Std.U8) :
    Except (Option Nat) (Nat × List Std.U8) :=
  if a.val < 128 then .ok (1, xs)
  else if a.val < 0xc2 || 0xf4 < a.val then .error (some 1)
  else match xs with
  | [] => .error none
  | b :: ys =>
    if !second a b then .error (some 1)
    else if a.val < 0xe0 then .ok (2, ys)
    else match ys with
    | [] => .error none
    | c :: zs =>
      if !cont c then .error (some 2)
      else if a.val < 0xf0 then .ok (3, zs)
      else match zs with
      | [] => .error none
      | d :: rest => if cont d then .ok (4, rest) else .error (some 3)

def scan : Nat → Nat → List Std.U8 → Result (Option core.str.error.Utf8Error)
  | _, _, [] => .ok none
  | 0, _, _ :: _ => .exhausted
  | n + 1, offset, a :: xs =>
    match first a xs with
    | .ok (width, rest) => scan n (offset + width) rest
    | .error len => .ok (some ⟨offset, len⟩)

end Utf8

def core.str.Str.is_empty (s : Str) : Result Bool := alloc.vec.Vec.is_empty s.bytes
def core.str.Str.len (s : Str) : Result Std.Usize := .ok s.bytes.len

def core.str.converts.from_utf8 (bytes : Slice Std.U8) :
    Result (core.result.Result Str core.str.error.Utf8Error) := do
  match ← Utf8.scan bytes.len.val 0 bytes.val with
  | none => return .Ok ⟨bytes⟩
  | some e => return .Err e

def core.str.Str.split_at (s : Str) (i : Std.Usize) : Result (Str × Str) :=
  match core.slice.Slice.split_at s.bytes i with
  | .ok (l, r) =>
    if r.val.head?.any Utf8.cont then .fail .panic else .ok (⟨l⟩, ⟨r⟩)
  | .fail _ => .fail .panic
  | .exhausted => .exhausted

def Str.eq (x y : Str) : Result Bool :=
  .ok (x.bytes.len.val == y.bytes.len.val && decide (x.bytes.val = y.bytes.val))

def Str.ne (x y : Str) : Result Bool := do return !(← Str.eq x y)

namespace alloc.string

abbrev String := Str

structure FromUtf8Error where
  bytes : alloc.vec.Vec Std.U8
  error : core.str.error.Utf8Error

def String.from_utf8 (bytes : alloc.vec.Vec Std.U8) :
    Result (core.result.Result String FromUtf8Error) := do
  match ← Utf8.scan bytes.len.val 0 bytes.val with
  | none => return .Ok ⟨bytes⟩
  | some e => return .Err ⟨bytes, e⟩

def String.new : Result String := .ok ⟨alloc.vec.Vec.new Std.U8⟩
def String.from_str (s : Str) : Result String := .ok s
def String.as_str (s : String) : Result Str := .ok s
def String.deref := String.as_str
def String.eq := Str.eq
def String.eq_str := Str.eq
def String.ne_str := Str.ne
def String.eq_slice := Str.eq
def String.ne_slice := Str.ne
def String.len := core.str.Str.len
def String.is_empty := core.str.Str.is_empty
def String.as_bytes (s : String) : Result (Slice Std.U8) := .ok s.bytes
def String.into_bytes (s : String) : Result (alloc.vec.Vec Std.U8) := .ok s.bytes
def String.clone (s : String) : Result String := .ok s
def CloneString : core.clone.Clone String := ⟨String.clone, some ⟨fun _ => rfl⟩⟩

def String.push_str (s : String) (t : Str) : Result String := do
  return ⟨← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 s.bytes t.bytes⟩

end alloc.string
end Aeneas.Bounded
