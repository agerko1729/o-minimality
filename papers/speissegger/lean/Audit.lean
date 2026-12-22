module

public import Speissegger
meta import Lean.Util.FoldConsts

/-!
# Type and dependency audit

Run with the same module path as the build. The environment includes
private proof objects. The dependency traversal adapts Alex Gerko's
Hilbert16 and Dulac audits, copyright 2026 Alex Gerko, 0BSD.
-/

open Lean Elab Command

set_option autoImplicit false

run_cmd do
  let env ← importModules #[{module := `Speissegger}] {} (level := .private)
  for (proof, statement) in
      #[ (``Speissegger.two_conjectures, ``Speissegger.Plain.TwoConjectures),
         (``Speissegger.main, ``Speissegger.Statement),
         (``Speissegger.answer, ``Speissegger.Question.Conjecture),
         (``Speissegger.course_2022, ``Speissegger.Question.Course),
         (``Speissegger.course_identification, ``Speissegger.Question.CourseIdentification),
         (``Speissegger.leaf_identification, ``Speissegger.Question.LeafEquivalence),
         (``Speissegger.signed_identification, ``Speissegger.Question.SignedEquivalence),
         (``Speissegger.orientation_identification, ``Speissegger.Question.OrientationEquivalence),
         (``Speissegger.composition_identification, ``Speissegger.Question.CompositionEquivalence),
         (``Speissegger.adapted_identification, ``Speissegger.Question.AdaptedEquivalence),
         (``Speissegger.cylindrical_identification, ``Speissegger.Question.Cylinders),
         (``Speissegger.family_answer, ``Speissegger.FamilyQuestion.Conjecture),
         (``Speissegger.cycle_answer, ``Speissegger.CycleQuestion.Conjecture),
         (``Speissegger.transition_answer, ``Speissegger.TransitionQuestion.Conjecture),
         (``Speissegger.limit_answer, ``Speissegger.LimitQuestion.Conjecture),
         (``Speissegger.Boundary.obstruction, ``Speissegger.Boundary.Obstruction),
         (``Speissegger.saddle_node, ``Speissegger.Example.SaddleNode),
         (``Speissegger.expansion_criterion, ``Speissegger.Question.ExpansionCriterion),
         (``Speissegger.resonant, ``Speissegger.Resonant.Saddle),
         (``Speissegger.initial_value_answer, ``Speissegger.InitialValue.Conjecture),
         (``Speissegger.local_cycle_answer, ``Speissegger.LocalCycles.Conjecture) ] do
    let some ci := env.find? proof | throwError "Missing theorem {proof}"
    unless ci.isTheorem && ci.levelParams.isEmpty && ci.type == mkConst statement do
      throwError "Incorrect type or unexpected parameters for {proof}"
    logInfo m!"{proof} has exact closed type {statement}"
  let mut pending : Array Name := #[]
  let mut localModules : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if Name.isPrefixOf `Speissegger m then
      localModules := localModules + 1
      for n in d.constNames do pending := pending.push n
  let start := pending.size
  if start == 0 then throwError "No project declarations"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let excluded := #[`Hilbert16.theoremA, `Hilbert16.H_finite, `Hilbert16.ODE.uniform,
    `DulacOmin.Returns.cycle_bound, `DulacOmin.Returns.degree_bound]
  let mut visited : NameSet := {}
  let mut count : Nat := 0
  while let some n := pending.back? do
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    count := count + 1
    let some ci := env.find? n | throwError "Missing dependency {n}"
    if excluded.contains n then throwError "Used an excluded limit-cycle bound {n}"
    if ci.isAxiom && !(allowed.contains n) then throwError "Unexpected axiom {n}"
    for k in ci.getUsedConstantsAsSet do
      unless visited.contains k do pending := pending.push k
  logInfo m!"Traversed {start} declarations in {localModules} local modules, {count} declarations in total."

#print axioms Speissegger.two_conjectures
#print axioms Speissegger.main
#print axioms Speissegger.course_identification
#print axioms Speissegger.answer
#print axioms Speissegger.family_answer
#print axioms Speissegger.Boundary.obstruction
