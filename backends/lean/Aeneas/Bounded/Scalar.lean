module
public import Aeneas.Bounded.Result

/-!
The width of a pointer belongs to the translation target, not to the machine
running Lean. The bounded backend currently accepts single 64-bit targets.
Keep `usize` distinct from `u64` even there (e.g. for trait resolution).
-/
@[expose] public section
namespace Aeneas.Bounded

inductive UScalarTy where
  | U8 | U16 | U32 | U64 | U128 | Usize
deriving DecidableEq, Repr

inductive IScalarTy where
  | I8 | I16 | I32 | I64 | I128 | Isize
deriving DecidableEq, Repr

def UScalarTy.bits : UScalarTy → Nat
  | .U8 => 8
  | .U16 => 16
  | .U32 => 32
  | .U64 | .Usize => 64
  | .U128 => 128

def IScalarTy.bits : IScalarTy → Nat
  | .I8 => 8
  | .I16 => 16
  | .I32 => 32
  | .I64 | .Isize => 64
  | .I128 => 128

def UScalarTy.size (t : UScalarTy) : Nat := 2 ^ t.bits
def IScalarTy.half (t : IScalarTy) : Int := 2 ^ (t.bits - 1)

structure UScalar (t : UScalarTy) where
  val : Nat
  bound : val < t.size
deriving DecidableEq, Repr

structure IScalar (t : IScalarTy) where
  val : Int
  bound : -t.half ≤ val ∧ val < t.half
deriving DecidableEq, Repr

namespace Std
abbrev U8 := UScalar .U8
abbrev U16 := UScalar .U16
abbrev U32 := UScalar .U32
abbrev U64 := UScalar .U64
abbrev U128 := UScalar .U128
abbrev Usize := UScalar .Usize
abbrev I8 := IScalar .I8
abbrev I16 := IScalar .I16
abbrev I32 := IScalar .I32
abbrev I64 := IScalar .I64
abbrev I128 := IScalar .I128
abbrev Isize := IScalar .Isize
end Std

def UScalar.max (t : UScalarTy) : UScalar t := ⟨t.size - 1, by cases t <;> decide⟩

def core.num.U8.MAX := UScalar.max .U8
def core.num.U16.MAX := UScalar.max .U16
def core.num.U32.MAX := UScalar.max .U32
def core.num.U64.MAX := UScalar.max .U64
def core.num.U128.MAX := UScalar.max .U128
def core.num.Usize.MAX := UScalar.max .Usize

instance : LT (UScalar t) := ⟨fun a b => a.val < b.val⟩
instance : LE (UScalar t) := ⟨fun a b => a.val ≤ b.val⟩
instance : LT (IScalar t) := ⟨fun a b => a.val < b.val⟩
instance : LE (IScalar t) := ⟨fun a b => a.val ≤ b.val⟩
instance (a b : UScalar t) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : UScalar t) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))
instance (a b : IScalar t) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : IScalar t) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

/-- Force the arithmetic result before putting it back in a loop state.
Otherwise each cursor contains a suspended projection of its predecessor.
A long sequence of increments then makes conversion compare deep trees.
Matching on `Nat` leaves a numeral predecessor in the successor branch. -/
def UScalar.checked (t : UScalarTy) : Nat → Result (UScalar t)
  | 0 => .ok ⟨0, by cases t <;> decide⟩
  | n + 1 => if h : n + 1 < t.size then .ok ⟨n + 1, h⟩ else .fail .integerOverflow

def IScalar.checked (t : IScalarTy) (n : Int) : Result (IScalar t) :=
  if h : -t.half ≤ n ∧ n < t.half then .ok ⟨n, h⟩ else .fail .integerOverflow

instance : HAdd (UScalar t) (UScalar t) (Result (UScalar t)) :=
  ⟨fun a b => UScalar.checked t (a.val + b.val)⟩
instance : HSub (UScalar t) (UScalar t) (Result (UScalar t)) :=
  ⟨fun a b => if b ≤ a then UScalar.checked t (a.val - b.val) else .fail .integerOverflow⟩
instance : HMul (UScalar t) (UScalar t) (Result (UScalar t)) :=
  ⟨fun a b => UScalar.checked t (a.val * b.val)⟩
instance : HDiv (UScalar t) (UScalar t) (Result (UScalar t)) :=
  ⟨fun a b => if b.val = 0 then .fail .divisionByZero else UScalar.checked t (a.val / b.val)⟩
instance : HMod (UScalar t) (UScalar t) (Result (UScalar t)) :=
  ⟨fun a b => if b.val = 0 then .fail .divisionByZero else UScalar.checked t (a.val % b.val)⟩

instance : HAdd (IScalar t) (IScalar t) (Result (IScalar t)) :=
  ⟨fun a b => IScalar.checked t (a.val + b.val)⟩
instance : HSub (IScalar t) (IScalar t) (Result (IScalar t)) :=
  ⟨fun a b => IScalar.checked t (a.val - b.val)⟩
instance : HMul (IScalar t) (IScalar t) (Result (IScalar t)) :=
  ⟨fun a b => IScalar.checked t (a.val * b.val)⟩

-- Signed remainder has the same exceptional case as signed division:
-- MIN % -1 panics even though the mathematical remainder is zero.
def IScalar.divRem (op : Int → Int → Int) (a b : IScalar t) : Result (IScalar t) :=
  if b.val = 0 then .fail .divisionByZero
  else if a.val = -t.half ∧ b.val = -1 then .fail .integerOverflow
  else IScalar.checked t (op a.val b.val)

instance : HDiv (IScalar t) (IScalar t) (Result (IScalar t)) := ⟨IScalar.divRem Int.tdiv⟩
instance : HMod (IScalar t) (IScalar t) (Result (IScalar t)) := ⟨IScalar.divRem Int.tmod⟩

def UScalar.wrap (t : UScalarTy) (n : Nat) : UScalar t :=
  ⟨n % t.size, Nat.mod_lt n (by cases t <;> decide)⟩

def IScalar.wrap (t : IScalarTy) (n : Int) : IScalar t :=
  ⟨(n + t.half) % (2 * t.half) - t.half, by
    have h : 0 < 2 * t.half := by cases t <;> decide
    have := Int.emod_nonneg (n + t.half) (Int.ne_of_gt h)
    have := Int.emod_lt_of_pos (n + t.half) h
    omega⟩

def UScalar.cast (t : UScalarTy) (x : UScalar s) := UScalar.wrap t x.val
def UScalar.hcast (t : IScalarTy) (x : UScalar s) := IScalar.wrap t x.val
def IScalar.cast (t : IScalarTy) (x : IScalar s) := IScalar.wrap t x.val
def IScalar.hcast (t : UScalarTy) (x : IScalar s) :=
  UScalar.wrap t (x.val % (t.size : Int)).toNat

-- Rust's boolean-to-integer cast is a zero extension, including for
-- signed destinations. It is total at every supported width.
def UScalar.cast_fromBool (t : UScalarTy) (x : Bool) : UScalar t :=
  ⟨x.toNat, by cases t <;> cases x <;> decide⟩

def IScalar.cast_fromBool (t : IScalarTy) (x : Bool) : IScalar t :=
  ⟨x.toInt, by cases t <;> cases x <;> decide⟩

end Aeneas.Bounded
