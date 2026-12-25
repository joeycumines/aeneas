import Aeneas.Bounded.Collections
import Lean

/-!
Compiled code stores a slice in the layout of `Aeneas.Bounded.Layout`. The code generator is told
to replace the projections and the constructors, but it cannot be told to replace a `match`. Code
that matches on a slice, or that was compiled before the replacements were known, would read
thunks as if they were the declared fields.
-/
namespace Aeneas.Bounded.Layout
open Lean Compiler LCNF

private def laidOut : List Name := [``Slice, ``ReverseView]

/-- What a body calls, and whether it touches a field of a slice as it is declared. -/
private partial def visit (code : Code .pure) (acc : Array Name × Bool) : Array Name × Bool :=
  match code with
  | .let decl rest => visit rest <| match decl.value with
    | .proj type .. => (acc.1, acc.2 || laidOut.contains type)
    | .const name .. => (acc.1.push name, acc.2 || laidOut.any (· ++ `mk == name))
    | _ => acc
  | .fun decl rest | .jp decl rest => visit rest (visit decl.value acc)
  | .cases c =>
    c.alts.foldl (fun acc alt => visit alt.getCode acc) (acc.1, acc.2 || laidOut.contains c.typeName)
  | _ => acc

/-- Fail if anything that `root` can reach reads or builds a slice as it is declared. -/
def check (root : Name) : CoreM Unit := do
  let env ← getEnv
  if (getDeclCore? env monoExt root).isNone then throwError "`{root}` has no compiled code to check"
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut raw : Array Name := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some { value := .code code, .. } := getDeclCore? env monoExt name | continue
    let (calls, touches) := visit code (#[], false)
    if touches then raw := raw.push name
    todo := todo ++ calls
  unless raw.isEmpty do throwError "compiled code ignores the layout of slices: {raw}"

end Aeneas.Bounded.Layout
