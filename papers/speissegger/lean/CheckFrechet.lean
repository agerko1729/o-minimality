module

public import Speissegger.Frechet
meta import Lean.Util.FoldConsts

/-!
# Independent checks on the physical and first-order meanings

The environment traversal adapts Alex Gerko's Hilbert16
and Dulac audits, copyright 2026 Alex Gerko, 0BSD.
-/

noncomputable section
open Set Filter Topology Speissegger.Frechet Speissegger.Analytic
open DulacOmin FirstOrder.Language.Structure
set_option autoImplicit false

namespace Independent

example : ∀ A S : Set ℝ, A.Definable₁ realLanguage S →
    ∃ n : ℕ, ∃ pieces : Fin n → Wilkie.UnaryPiece, S = ⋃ k, (pieces k).carrier :=
  planar_frechet.1

/-- Only the two endpoints are required to be regular. The equation
is imposed even at the endpoints. A first hit may start on the target. -/
example (m : ℕ) (V : (Fin m → ℝ) × (ℝ × ℝ) → ℝ × ℝ) (a : Fin m → ℝ) (γ : ℝ → ℝ × ℝ)
    (hc : ContinuousOn γ (Icc 0 1)) (hg : DefMap sourceAtoms (Icc 0 1) γ)
    (hv : ∀ t ∈ Icc 0 1, AnalyticAt ℝ V (a,γ t))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) :
    ∃ B ∈ 𝓝 a, ∃ δ > (0:ℝ), ∀ (S : Set ((Fin m → ℝ) × (ℝ × ℝ))), Definable sourceAtoms S →
      ∀ (n : ℕ) (e : (Fin n → ℝ) →L[ℝ] ((Fin m → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ),
        ∃ R : realLanguage.Relations n, ∀ w,
          let p := (e w).1.1
          let x := (e w).1.2.1
          let y := (e w).1.2.2
          let ε := (e w).2
          RelMap R w ↔ p ∈ B ∧ 0 < ε ∧ ε < δ ∧ (p,y) ∈ S ∧
            ∃ (T : ℝ) (η : ℝ → ℝ × ℝ), 0 < T ∧ η 0 = x ∧ η T = y ∧
              (∀ t ∈ Icc 0 T, HasDerivAt η (V (p,η t)) t) ∧
              (∀ t ∈ Icc 0 T, V (p,η t) ≠ 0) ∧ (∀ t ∈ Ioo 0 T, (p,η t) ∉ S) ∧
              ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
                f 0 = 0 ∧ f 1 = T ∧ ∀ t ∈ Icc 0 1,
                  Real.sqrt (((η (f t)).1-(γ t).1)^2+((η (f t)).2-(γ t).2)^2) < ε := by
  obtain ⟨B,hb,_,δ,hd,hh⟩ := (planar_frechet.2.1 _ V a γ hc hv hx hy).2 hg Gauge.euclidean
    planar_frechet.2.2.2.2
  refine ⟨B,hb,δ,hd,fun S hS n e => ?_⟩
  obtain ⟨R,hR⟩ := (hh S hS).2 n e
  refine ⟨R,fun w => (hR w).trans ?_⟩
  constructor
  · rintro ⟨⟨hp,⟨hε,he⟩,T,η,⟨ht,hd,hr,_⟩,hx,hy,ho,f,hc,hm,h₀,h₁,h⟩,hs⟩
    exact ⟨hp,hε,he,hs,T,η,ht,hx,hy,hd,hr,ho,f,hc,hm,h₀,h₁,fun t hq =>
      (Gauge.euclidean_dist _ _).symm.trans_lt (h t hq)⟩
  rintro ⟨hp,hε,he,hs,T,η,ht,hx,hy,hd,hr,ho,f,hc,hm,h₀,h₁,h⟩
  exact ⟨⟨hp,⟨hε,he⟩,T,η,⟨ht,hd,hr,fun _ _ => mem_univ _⟩,hx,hy,ho,f,hc,hm,h₀,h₁,fun t hq =>
    (Gauge.euclidean_dist _ _).trans_lt (h t hq)⟩,hs⟩

end Independent

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `Speissegger.Frechet }] {} (level := .private)
  for n in #[``Speissegger.Frechet.planar_frechet] do
    let some ci := env.find? n | throwError "Missing theorem {n}"
    unless ci.isTheorem && ci.levelParams.isEmpty && !ci.type.isForall do
      throwError "Unexpected theorem parameters for {n}"
  let mut pending : Array Name := #[]
  let mut modules : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if Name.isPrefixOf `Speissegger m then
      modules := modules + 1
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
  logInfo m!"Audited {start} declarations and {count} total dependencies from {modules} project modules."

#print axioms Speissegger.Frechet.measured_distance
#print axioms Speissegger.Frechet.map_distance
#print axioms Speissegger.Frechet.analytic_split
#print axioms Speissegger.Frechet.analytic_passages
#print axioms Speissegger.Frechet.polynomial_passages
#print axioms Speissegger.Frechet.planar_frechet
