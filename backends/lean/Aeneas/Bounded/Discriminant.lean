module
public import Aeneas.Bounded.Scalar
public import Aeneas.Data.Discriminant.Generate
public meta import Aeneas.Data.Discriminant.Generate

public section
namespace Aeneas.Bounded

export Aeneas.Std.Discriminant (read_discriminant)
open Lean Elab Term Command

syntax (name := readBoundedDiscriminant) "bounded_discriminant" ident ("["num,*"]")? : attr

meta def discriminantCmds (declName : Name) (stx : Syntax) : TermElabM (List Syntax) := do
  let `(attr| bounded_discriminant $ty $[[$xs,*]]?) := stx
    | throwUnsupportedSyntax
  let ty := mkIdent (`Aeneas.Bounded.Std ++ ty.getId)
  let values := xs.map fun ns => ns.getElems.toList.map TSyntax.getNat
  let mkValue (n : Nat) : TermElabM Term := do
    let lit := Syntax.mkNumLit (toString n)
    `(⟨$lit, by decide⟩)
  Aeneas.Discriminant.generateReadDiscriminantCmdsWith declName ty mkValue values

public meta initialize boundedDiscriminantAttribute : AttributeImpl ← do
  let attr : AttributeImpl := {
    name := `readBoundedDiscriminant
    descr := "Generate a discriminant reader with a target-sized scalar"
    add := fun declName stx _ => liftCommandElabM do
      let cmds ← liftTermElabM (discriminantCmds declName stx)
      cmds.forM elabCommand
  }
  registerBuiltinAttribute attr
  pure attr

end Aeneas.Bounded
