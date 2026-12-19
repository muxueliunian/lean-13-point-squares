import Lean.Replay
import Lean.Util.Sorry

/-!
Offline audit for this project's ordinary (non-module-system) Lean files.
Run from the package root after building, for example
`lake env lean --run Replay.lean Plain PathFive`.
Every transitive project dependency is read from the local build directory.
Only Init and the explicitly imported Mathlib modules are loaded into the
starting environment. This file is a separate diagnostic, not a dependency
of the proofs.
-/

open Lean

private def readLocal (m : Name) : IO ModuleData := do
  let rel := m.toString.replace "." "/"
  let source : System.FilePath := rel ++ ".lean"
  let artifact := System.FilePath.mk ".lake/build/lib/lean" / (rel ++ ".olean")
  unless ← source.pathExists do
    throw <| IO.userError s!"Expected local project source {source}"
  let (data, _) ← readModuleData artifact
  if data.isModule then
    throw <| IO.userError s!"Split module data are not supported for {m}"
  return data

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw <| IO.userError "Provide one or more local module names without the .lean suffix."
  initSearchPath (← findSysroot)
  let mut todo := args.map String.toName
  let mut visited : NameSet := {}
  let mut external : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut nThms := 0
  let mut nMods := 0
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if visited.contains m then continue
    visited := visited.insert m
    let data ← readLocal m
    for i in data.imports do
      if i.module.getRoot == `Mathlib || i.module == `Init then
        if !external.any (fun j => j.module == i.module) then
          external := external.push i
      else
        todo := i.module :: todo
    for c in data.constants do
      if c.isAxiom || c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"Forbidden declaration {c.name} in {m}"
      if c.type.hasSorry || (c.value? true).any Expr.hasSorry then
        throw <| IO.userError s!"Placeholder in {c.name} in {m}"
      if decls.contains c.name then
        throw <| IO.userError s!"Repeated declaration {c.name} in {m}"
      if let .thmInfo _ := c then nThms := nThms + 1
      decls := decls.insert c.name c
    nMods := nMods + 1
    IO.println s!"Read {m} ({data.constants.size} declarations)"
  if nThms == 0 then throw <| IO.userError "No local theorems to replay"
  let base ← importModules external {} (trustLevel := 0)
  for m in base.header.moduleNames do
    if visited.contains m then
      throw <| IO.userError s!"Project module {m} already imported by the baseline"
  for (n, _) in decls do
    if base.contains n then
      throw <| IO.userError s!"Baseline already contains {n}"
  IO.println s!"Replaying {nMods} modules against {base.header.modules.size} external modules"
  let checked ← base.replay decls
  for (n, _) in decls do
    unless checked.contains n do
      throw <| IO.userError s!"Missing replayed declaration {n}"
  IO.println s!"Kernel replay passed for {decls.size} declarations including {nThms} theorems"
