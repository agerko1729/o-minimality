import Lean

/-! Query theorem dependencies in the compiled import graph of an entry module.
    Include constants referenced in types and private bodies. -/

open Lean

private abbrev Edges := Std.HashMap Name (Array Name)

private def reachable (edges : Edges) (start : Array Name) : IO NameSet := do
  let mut todo := start
  let mut seen : NameSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    for d in edges.getD n #[] do
      todo := todo.push d
  return seen

def main (args : List String) : IO Unit := do
  let transitive := args.head? == some "--transitive"
  let [entry, target] := (if transitive then args.drop 1 else args)
    | throw (IO.userError "Expected [--transitive] ENTRY_MODULE TARGET_MODULE")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := entry.toName }] {} (level := .private)
  let some idx := env.getModuleIdx? target.toName
    | throw (IO.userError s!"{target} is absent from the import graph of {entry}")
  let names := env.header.moduleNames
  let data := env.header.moduleData
  -- Restrict the scan to modules that could refer to this one.
  let mut importers : Edges := {}
  for m in names, info in data do
    for i in info.imports do
      importers := importers.insert i.module ((importers.getD i.module #[]).push m)
  let scope ← reachable importers #[target.toName]
  let seed := data[idx]!.constNames
  let mut owned : NameSet := {}
  for n in seed do
    owned := owned.insert n
  let mut users : Edges := {}
  let mut direct : NameSet := {}
  let mut theorems : Array (Name × Name) := #[]
  for m in names, info in data do
    if m == target.toName || !scope.contains m then continue
    for n in info.constNames do
      let some ci := env.find? n | throw (IO.userError s!"Missing declaration {n}")
      if ci.isTheorem then
        theorems := theorems.push (m, n)
      else if !transitive then continue
      for d in ci.getUsedConstantsAsSet do
        if owned.contains d then direct := direct.insert n
        if transitive then
          users := users.insert d ((users.getD d #[]).push n)
  let indirect ← reachable users seed
  IO.println "module\ttheorem\tuse"
  for (m, n) in theorems do
    if direct.contains n then
      IO.println s!"{m}\t{n}\tdirect"
    else if indirect.contains n then
      IO.println s!"{m}\t{n}\tindirect"
