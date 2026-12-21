module

import Lean.Environment
meta import Lean.Environment

/-! List project modules for optional replay after building the requested targets.
Read only the imports in each module's `.olean` file, without loading the full environment. -/

open Lean

private def projectModules (target : String) (excluded : NameSet := ∅) : IO (Array Name) := do
  let root := target.toName
  unless (`J2).isPrefixOf root do
    throw <| IO.userError s!"expected a J2 module, got {target}"
  let mut pending := [root]
  let mut seen := excluded
  let mut names := #[]
  while let cur :: rest := pending do
    pending := rest
    if seen.contains cur then continue
    seen := seen.insert cur
    names := names.push cur
    let (data, _) ← readModuleData (← findOLean cur)
    for imp in data.imports do
      if (`J2).isPrefixOf imp.module then pending := imp.module :: pending
  return names

/-- Print all reachable J2 modules, including the requested module itself.
An optional second module subtracts its entire dependency closure. -/
public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (target, earlier) ← match args with
    | [target] => pure (target, #[])
    | [target, earlier] => pure (target, ← projectModules earlier)
    | _ => throw <| IO.userError "usage: lean --run Checks/ProjectModules.lean TARGET [EARLIER]"
  let modules ← projectModules target (NameSet.ofList earlier.toList)
  for n in (modules.map Name.toString).qsort (· < ·) do IO.println n
