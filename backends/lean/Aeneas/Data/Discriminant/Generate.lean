module
public import Lean
public meta import Lean.Elab.Deriving.Util
public section

namespace Aeneas
open Lean Elab Term Meta
open Lean.Parser.Term Command

namespace Std

/-- This typeclass models the discriminant reads which sometimes happen in Rust. -/
class Discriminant (α : Type u) (β : outParam (Type v)) where
  read_discriminant : α → β

export Discriminant (read_discriminant)

end Std

namespace Discriminant

meta initialize registerTraceClass `Discriminant

/-- Generate the match and instance independently of the scalar representation.
    Adapted from `Lean.Elab.Deriving.BEq`. -/
meta def generateReadDiscriminantCmdsWith (declName : Name) (ty : Term)
    (mkValue : Nat → TermElabM Term) (discrValues : Option (List Nat)) :
    TermElabM (List Syntax) := do
  let env ← getEnv
  let some decl := env.findAsync? declName
    | throwError "Could not find declaration {declName}"
  let indVal ← match decl.constInfo.get with
    | .inductInfo const => pure const
    | _ => throwError "Declaration is not an inductive: {declName}"

  -- `mkHeader` also adds a typeclass instance for each generic type. We
  -- only need the parameters and the first of the two value binders.
  let header ← Lean.Elab.Deriving.mkHeader ``Std.Discriminant 2 indVal
  trace[Discriminant] "numParams: {indVal.numParams}"
  let params := header.binders.extract 0 indVal.numParams
  let binders := params ++ [header.binders[header.binders.size - 2]!]
  let values := discrValues.getD (List.range indVal.ctors.length)
  if values.length ≠ indVal.ctors.length then
    throwError "Invalid number of discriminants: got {values.length}, expected {indVal.ctors.length}"

  let alts : List (TSyntax `Lean.Parser.Term.matchAltExpr) ←
    (indVal.ctors.zip values).mapM fun (ctorName, tag) => do
      let ctorInfo ← getConstInfoCtor ctorName
      let value ← mkValue tag
      let mut patterns := #[]
      for _ in 0...(indVal.numIndices + ctorInfo.numFields) do
        patterns := patterns.push (← `(_))
      let pat ← `($(mkIdent ctorName):ident $patterns:term*)
      `(matchAltExpr| | $pat => $value:term)
  let alts := alts.toArray
  let varName := header.targetNames[0]!
  let discr : TSyntax ``Parser.Term.matchDiscr ←
    `(Parser.Term.matchDiscr| $(mkIdent varName):term)
  let discrs : Array (TSyntax `Lean.Parser.Term.matchDiscr) := #[discr]
  let body ← `(match $[$discrs],* with $alts:matchAlt*)
  let auxFunName := Name.mkStr declName "read_discriminant"
  let defStx ← `(@[expose] public def $(mkIdent auxFunName):ident
    $binders:bracketedBinder* : $ty := $body:term)

  let args := header.argNames.map mkIdent
  let instStx ← `(@[expose] public instance $params:bracketedBinder* :
      Aeneas.Std.Discriminant ($header.targetType) ($ty) where
      read_discriminant := @$(mkIdent auxFunName):ident $args*)
  pure [defStx, instStx]

end Discriminant
end Aeneas
