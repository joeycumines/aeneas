module
public import Aeneas.Data.Discriminant.Generate
public meta import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Notations
public meta import Mathlib.Data.List.Monad
public section

namespace Aeneas

open Lean Elab Term Meta
open Lean.Parser.Term Command

namespace Discriminant

inductive ScalarTy where
| U8 | U16 | U32 | U64 | U128 | Usize
| I8 | I16 | I32 | I64 | I128 | Isize

meta def mkScalarValue (ty : ScalarTy) (val : Nat) : TermElabM Term := do
  let value := Syntax.mkNumLit (toString val)
  match ty with
  | .U8 => `($(value)#u8)
  | .U16 => `($(value)#u16)
  | .U32 => `($(value)#u32)
  | .U64 => `($(value)#u64)
  | .U128 => `($(value)#u128)
  | .Usize => `($(value)#usize)
  | .I8 => `($(value)#i8)
  | .I16 => `($(value)#i16)
  | .I32 => `($(value)#i32)
  | .I64 => `($(value)#i64)
  | .I128 => `($(value)#i128)
  | .Isize => `($(value)#isize)

meta def mkScalarTy (ty : ScalarTy) : TermElabM Term := do
  match ty with
  | .U8 => `(_root_.Aeneas.Std.U8)
  | .U16 => `(_root_.Aeneas.Std.U16)
  | .U32 => `(_root_.Aeneas.Std.U32)
  | .U64 => `(_root_.Aeneas.Std.U64)
  | .U128 => `(_root_.Aeneas.Std.U128)
  | .Usize => `(_root_.Aeneas.Std.Usize)
  | .I8 => `(_root_.Aeneas.Std.I8)
  | .I16 => `(_root_.Aeneas.Std.I16)
  | .I32 => `(_root_.Aeneas.Std.I32)
  | .I64 => `(_root_.Aeneas.Std.I64)
  | .I128 => `(_root_.Aeneas.Std.I128)
  | .Isize => `(_root_.Aeneas.Std.Isize)

meta def generateReadDiscriminantCmds (declName : Name) (ty : ScalarTy) (discrValues : Option (List Nat)) :
    TermElabM (List Syntax) := do
  generateReadDiscriminantCmdsWith declName (← mkScalarTy ty) (mkScalarValue ty) discrValues

/-- Given an inductive declaration name and an optional list of values, generate an instance
of `Std.Discriminant`. If the list of values is not provided, we use values `0`, `1`, etc. -/
meta def generateReadDiscriminant (declName : Name) (ty : ScalarTy) (discrValues : Option (List Nat)) :
  CommandElabM Unit := do
  let cmds ← liftTermElabM (generateReadDiscriminantCmds declName ty discrValues)
  cmds.forM elabCommand

syntax (name := readDiscriminant) "discriminant" ident ("["num,*"]")? : attr

meta def elabTypeToken (stx : Syntax) : AttrM ScalarTy :=
  match stx.getId with
  | `u8 => pure ScalarTy.U8
  | `u16 => pure ScalarTy.U16
  | `u32 => pure ScalarTy.U32
  | `u64 => pure ScalarTy.U64
  | `u128 => pure ScalarTy.U128
  | `usize => pure ScalarTy.Usize
  | `i8 => pure ScalarTy.I8
  | `i16 => pure ScalarTy.I16
  | `i32 => pure ScalarTy.I32
  | `i64 => pure ScalarTy.I64
  | `i128 => pure ScalarTy.I128
  | `isize => pure ScalarTy.Isize
  | _ => throwUnsupportedSyntax

meta def elabReadDiscriminantAttribute (stx : Syntax) : AttrM (ScalarTy × Option (List Nat)) :=
  withRef stx do
    match stx with
    | `(attr| discriminant $ty) => do
      trace[Discriminant] "Elaborating discriminant attribute without values"
      pure (← elabTypeToken ty, none)
    | `(attr| discriminant $ty [$x,*]) => do
      trace[Discriminant] "Elaborating discriminant attribute with values: {x.getElems}"
      pure (← elabTypeToken ty, some ((x.getElems.toList.map Syntax.isNatLit?).map Option.get!))
    | _ => throwUnsupportedSyntax

public meta initialize discriminantAttribute : AttributeImpl ← do
  let attrImpl : AttributeImpl := {
    name := `readDiscriminant
    descr := "Generates an instance of `Std.Discriminant` for the given inductive"
    add := fun declName stx attrKind => do
      -- Elaborate the attribute
      let (ty, values) ← elabReadDiscriminantAttribute stx
      -- Generate the definitions
      liftCommandElabM (generateReadDiscriminant declName ty values)
  }
  registerBuiltinAttribute attrImpl
  pure attrImpl

namespace Test

  open Aeneas.Std

  mutual

  inductive Foo (α β : Type) where
  | Bar (y : Nat)
  | Baz (x : α) (y : β)

  inductive Foo1 (α β : Type) where
  | Variant1 | Variant2

  end

  inductive Foo2 where
  | Variant1
  | Variant2

  inductive Foo3 where
  | Variant1
  | Variant2

  #eval generateReadDiscriminant ``Foo .U8 (some [3, 4])
  #eval generateReadDiscriminant ``Foo1 .I8 none
  #eval generateReadDiscriminant ``Foo2 .I16 none
  #eval generateReadDiscriminant ``Foo3 .Isize (some [3, 4])

  #guard read_discriminant Foo2.Variant1 = 0#i16
  #guard read_discriminant Foo3.Variant1 = 3#isize
  #guard read_discriminant Foo3.Variant2 = 4#isize

end Test

end Discriminant

end Aeneas
