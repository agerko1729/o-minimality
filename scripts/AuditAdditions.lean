import Lean

/-! Check every new declaration, including private proofs. The target list
also specifies the expected closed proposition for each joint theorem. -/

open Lean

/-- Public object hashes do not cover private proof bodies. In particular, an
old Scales object can have the right interface but export two obsolete aliases.
Test the direct edges here so a mixed cache fails before a 1.4 GB export. -/
def checkScales (env : Environment) : IO Unit := do
  let n := `Speissegger.Subanalytic.Gap.collect
  let some proof := env.find? n | throw (IO.userError s!"Missing {n}")
  let refs := proof.getUsedConstantsAsSet
  unless refs.contains `ite_eq_left && refs.contains `ite_eq_right &&
      !(refs.contains `if_pos || refs.contains `if_neg) do
    let path ← findOLean `Speissegger.Subanalytic.Scales
    throw (IO.userError s!"Unexpected {n} proof in {path}.private. Expected ite_eq_left/ite_eq_right without if_pos/if_neg. Rebuild Scales from the pinned source. See docs/CompactExport.md.")

def main (args : List String) : IO Unit := do
  let entry :: src :: targets :: others := args
    | throw (IO.userError "Expected a module, source directory and target list")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := entry.toName }] {} (level := .private)
  if entry == "CompactProof" || entry == "CyclicityProof" || entry == "LineProof" then
    checkScales env
  let roots ← IO.mkRef #[entry.toName]
  for dir in src :: others do
    let prefixName := if (System.FilePath.mk dir).fileName == some entry then
      entry.toName else Name.anonymous
    forEachModuleInDir (System.FilePath.mk dir) fun m => do
      roots.modify (·.push (prefixName ++ m))
  let modules ← roots.get
  for m in modules do
    unless env.header.moduleNames.contains m do
      throw (IO.userError s!"Module {m} missing from the import graph of {entry}")
  let mut pending : Array Name := #[]
  let mut count := 0
  for line in ← IO.FS.lines targets do
    let n :: spec := (line.trimAscii.toString.splitOn " ").map String.toName
      | throw (IO.userError "Empty target")
    let some ci := env.find? n | throw (IO.userError s!"Missing target {n}")
    unless ci.isTheorem do throw (IO.userError s!"Expected a theorem at {n}")
    match spec with
    | [] => pure ()
    | [p] =>
      unless ci.levelParams.isEmpty && ci.type == mkConst p do
        throw (IO.userError s!"Expected closed theorem {n} of type {p}")
    | _ => throw (IO.userError s!"Malformed target {n}")
    pending := pending.push n
    count := count + 1
  if count == 0 then throw (IO.userError "Empty target list")
  for m in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains m then
      pending := pending ++ data.constNames
  let declarations := pending.size - count
  if declarations == 0 then throw (IO.userError "No project declarations")
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let excluded := #[`Hilbert16.theoremA, `Hilbert16.H_finite, `Hilbert16.ODE.uniform,
      `DulacOmin.Returns.cycle_bound, `DulacOmin.Returns.degree_bound]
  let mut seen : NameSet := {}
  let mut visited := 0
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    visited := visited + 1
    let some ci := env.find? n | throw (IO.userError s!"Missing dependency {n}")
    if excluded.contains n then throw (IO.userError s!"Excluded dependency {n}")
    if ci.isAxiom && !allowed.contains n then throw (IO.userError s!"Unexpected axiom {n}")
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do pending := pending.push d
  IO.println s!"{entry}: {count} targets, {declarations} declarations, {visited} including dependencies"
