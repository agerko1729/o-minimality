import LeanExport.Parse
import Lean.Util.FoldConsts

/-! # Paths through the exported declarations

An edge indicates a direct reference in the type or value, or a reference
to a constructor or inductive type as in Lean's getUsedConstantsAsSet.
A breadth-first traversal finds shortest paths. These give reading aids.
The type, axiom and kernel checks in the main audit are separate.
-/

open Lean
set_option autoImplicit false

private def paths (env : LeanExport.ExportedEnv) (start : Name)
    (wanted : List Name) : IO Unit := do
  if !env.constMap.contains start then
    throw <| IO.userError s!"Missing root {start}"
  let mut parent : Std.HashMap Name Name := {}
  let mut pending := #[start]
  parent := parent.insert start start
  let mut i := 0
  while i < pending.size do
    let name := pending[i]!
    i := i + 1
    let some node := env.constMap[name]? | throw <| IO.userError s!"Missing declaration {name}"
    for next in node.getUsedConstantsAsSet do
      if !(parent.contains next) then
        parent := parent.insert next name
        pending := pending.push next
  IO.println s!"{start} reaches {pending.size} constants, including itself."
  for target in wanted do
    if parent.contains target then
      let mut path := []
      let mut n := target
      while n != start do
        path := n :: path
        n := parent[n]!
      let unit := if path.length == 1 then "reference" else "references"
      IO.println s!"{target} ({path.length} {unit})"
      for step in (start :: path) do IO.println s!"    {step}"
    else
      IO.println s!"{target} is absent from this traversal."

def main (args : List String) : IO Unit := do
  let file :: rest := args | throw <| IO.userError "Expected a Lean proof export"
  let handle ← IO.FS.Handle.mk file .read
  let env ← LeanExport.parseStream (.ofHandle handle)
  match rest with
  | root :: other => paths env root.toName (other.map String.toName)
  | [] =>
    paths env `Speissegger.two_conjectures
      [`DulacOmin.source_oMinimal, `Wilkie.complement,
       `Hilbert16.Interior.Bridge.initial_source, `Hilbert16.Interior.Bridge.supply_source,
       `JordanCurve.component_boundary_eq, `Speissegger.Singular.cover,
       `Speissegger.Regular.source_atom, `Speissegger.Regular.Reading.uniform,
       `Speissegger.Subanalytic.Phase.coverage, `Hilbert16.theoremA]
    paths env `Speissegger.Sphere.intrinsic_cells
      [`DulacOmin.Returns.Segment.single, `JordanCurve.component_boundary_eq]
    if env.constMap.contains `Speissegger.main then
      paths env `Speissegger.main
        [`Speissegger.Subanalytic.Phase.coverage, `Speissegger.InitialValue.families,
         `Speissegger.LocalCycles.families, `Speissegger.Regular.source_atom, `Hilbert16.theoremA]
