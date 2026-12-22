module

public import Speissegger.Regular
meta import Lean.Util.FoldConsts

/-!
# Independent statement and axiom checks

The private-environment traversal is adapted from CheckTransitions.lean and
the upstream DulacOmin and Hilbert16 audits, copyright 2026 Alex Gerko, 0BSD.
-/

noncomputable section
open Set Filter Topology Speissegger.Regular DulacOmin FirstOrder.Language.Structure
set_option autoImplicit false

namespace Independent

/-- The analytic input mentions no layouts, jets, trees or source atoms. -/
example (f : ℝ → ℝ) (G : ℂ → ℂ) (C : ℝ) (hc : 0 < C)
    (a : ℕ → ℝ) (ha : 0 < a 0) (hm : StrictMono a) (hu : Tendsto a atTop atTop)
    (p : ℕ → Polynomial ℂ)
    (hr : ∀ᶠ t : ℝ in atTop, G t = (f (Real.exp (-t)) : ℂ))
    (hg : ∀ w s : ℂ, 0 < w.re → 0 < s.re → s^2 = 1+w → AnalyticAt ℂ G (w+C*s))
    (hb : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ w s : ℂ, 0 < w.re → 0 < s.re → s^2 = 1+w →
      ∀ z : ℂ, z = w+C*s → R ≤ z.re →
        ‖G z - ∑ i ∈ Finset.range (n+1), (p i).eval z * Complex.exp ((-a i : ℝ)*z)‖
          ≤ ε * Real.exp (-a n*z.re)) : QuadraticExpansion f := by
  refine ⟨C, ⟨a,ha,hm,hu,p⟩, G, hc, ?_, hr, ?_⟩
  · rintro _ ⟨w,s,hw,hs,he,rfl⟩
    exact hg w s hw hs he
  intro n ε hε
  obtain ⟨R,hR⟩ := hb n ε hε
  refine ⟨R,?_⟩
  rintro z ⟨w,s,hw,hs,he,hz⟩ h
  exact hR w s hw hs he z hz h

/-- The language and radii are fixed before naming any germ, formula
or parameter set. The graph evaluates the actual germ on an open interval. -/
example :
    let D := {f : ℝ → ℝ | QuadraticExpansion f}
    ∃ r : D → ℝ, (∀ f, 0 < r f) ∧
      let L := Named.language D r false (fun _ => ∅)
      (∀ f : D, ∃ R : L.Relations 2, ∀ x : Fin 2 → ℝ, RelMap R x ↔
        (0 < x 0 ∧ x 0 < r f / 2) ∧ f.val (x 0) = x 1) ∧
      (∀ A S : Set ℝ, A.Definable₁ L S →
        ∃ n : ℕ, ∃ p : Fin n → Wilkie.UnaryPiece, S = ⋃ i, (p i).carrier) := by
  obtain ⟨r,hr,hm,_⟩ := quadratic_language
  refine ⟨r,hr,?_,hm⟩
  intro f
  refine ⟨Named.Relations.transition (Named.Representative.short f (hr f)), fun x => ?_⟩
  change (x 0,x 1) ∈ (Named.Representative.short f (hr f)).graph ↔ _
  rw [Named.Representative.short_graph]
  rfl

end Independent

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `Speissegger.Regular }] {} (level := .private)
  for n in #[``Speissegger.Regular.almost_regular, ``Speissegger.Regular.quadratic_language,
      ``Speissegger.Regular.joint_language] do
    let some ci := env.find? n | throwError "Missing theorem {n}"
    unless ci.isTheorem && ci.levelParams.isEmpty && !ci.type.isForall do
      throwError "Unexpected theorem parameters for {n}"
  let roots := #[`Speissegger.Regular, `Speissegger.Regular.Action, `Speissegger.Regular.Expansion,
    `Speissegger.Regular.Extraction, `Speissegger.Regular.Family, `Speissegger.Regular.Geometry,
    `Speissegger.Regular.Model, `Speissegger.Regular.Quadratic, `Speissegger.Regular.Regularity,
    `Speissegger.Regular.Source]
  let mut pending : Array Name := #[]
  for m in roots do
    unless env.header.moduleNames.contains m do throwError "Missing module {m}"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if roots.contains m then
      for n in d.constNames do pending := pending.push n
  let start := pending.size
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let excluded := #[``Hilbert16.theoremA, ``Hilbert16.H_finite, ``Hilbert16.ODE.uniform]
  let mut visited : NameSet := {}
  let mut count : Nat := 0
  while let some n := pending.back? do
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    count := count + 1
    let some ci := env.find? n | throwError "Missing dependency {n}"
    if excluded.contains n then throwError "Used the final Hilbert16 theorem {n}"
    if ci.isAxiom && !(allowed.contains n) then throwError "Unexpected axiom {n}"
    for k in ci.getUsedConstantsAsSet do
      unless visited.contains k do pending := pending.push k
  if start == 0 then throwError "Empty audit"
  logInfo m!"Audited {start} declarations and {count} total dependencies from {roots.size} modules."

#print axioms Speissegger.Regular.almost_regular
#print axioms Speissegger.Regular.quadratic_language
#print axioms Speissegger.Regular.joint_language
