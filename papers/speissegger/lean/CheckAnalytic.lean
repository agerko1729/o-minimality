module

public import Speissegger.Analytic.Language
public import Speissegger.Scalar
meta import Lean.Util.FoldConsts

/-!
# Checks on the analytic equations and first-order meanings

The private-environment traversal adapts Alex Gerko's Hilbert16
and Dulac audits, copyright 2026 Alex Gerko, 0BSD.
-/

noncomputable section
open Set Speissegger.Analytic DulacOmin FirstOrder.Language.Structure
set_option autoImplicit false

namespace Independent

example (p : Fin 2 → ℝ) (q : Fin 1 → ℝ) (a : ℝ) (r : Fin 0 → ℝ) :
    funMap (L := realLanguage) (Named.Operations.constant a) r = a ∧
    funMap (L := realLanguage) Named.Operations.add p = p 0 + p 1 ∧
    funMap (L := realLanguage) Named.Operations.mul p = p 0 * p 1 ∧
    funMap (L := realLanguage) Named.Operations.neg q = -q 0 ∧
    funMap (L := realLanguage) (Named.Operations.exp rfl) q = Real.exp (q 0) ∧
    (RelMap (L := realLanguage) Named.Relations.lt p ↔ p 0 < p 1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩

example (n : ℕ) (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : AnalyticOnNhd ℝ f (Icc a b)) (x : Fin n → ℝ) :
    funMap (L := realLanguage) (Named.Operations.restricted a b f hf) x =
      (Icc a b).indicator f x := rfl

example : ∀ A S : Set ℝ, A.Definable₁ realLanguage S →
    ∃ n : ℕ, ∃ pieces : Fin n → Wilkie.UnaryPiece, S = ⋃ k, (pieces k).carrier :=
  planar_analytic.1

/-- Joint fields need only be analytic on a neighbourhood of the
indicated compact set. The field has no nondegeneracy assumption. -/
example (m n : ℕ) (B : Set (Fin m → ℝ)) (V : (Fin m → ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hc : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : ℝ × ℝ) 1))
    (W H : Set ((Fin m → ℝ) × (ℝ × ℝ)))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (h₀ : W ⊆ B ×ˢ Metric.ball 0 1) (h₁ : ∀ a ∈ B, {x | (a,x) ∈ H} ⊆ Metric.ball 0 1)
    (h₂ : ∀ a ∈ B, IsPreconnected {x | (a,x) ∈ W})
    (h₃ : ∀ a ∈ B, Disjoint {x | (a,x) ∈ H} {x | (a,x) ∈ W})
    (e : (Fin n → ℝ) →L[ℝ] ((Fin m → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    ∃ R : realLanguage.Relations n, ∀ w,
      let a := (e w).1.1
      let x := (e w).1.2.1
      let y := (e w).1.2.2
      let z := (e w).2
      RelMap R w ↔ (a,x) ∈ W ∧ (a,y) ∈ W ∧
        ∃ (t : ℝ) (γ : ℝ → ℝ × ℝ), 0 < t ∧ γ 0 = x ∧ γ t = y ∧
          (∀ s ∈ Icc 0 t, HasDerivAt γ (V (a,γ s)) s) ∧
          (∀ s ∈ Icc 0 t, V (a,γ s) ≠ 0) ∧ (∀ s ∈ Ioo 0 t, (a,γ s) ∈ H) ∧ z ∈ γ '' Icc 0 t := by
  obtain ⟨R,hR⟩ := ((planar_analytic.2.1 (Fin m → ℝ) B V hc hb ha).1 W H hw hh h₀ h₁ h₂ h₃).2 n e
  refine ⟨R,fun w => (hR w).trans ?_⟩
  constructor
  · rintro ⟨h₀,h₁,t,γ,⟨ht,hd,hr,hi⟩,hx,hy,hz⟩
    exact ⟨h₀,h₁,t,γ,ht,hx,hy,hd,hr,hi,hz⟩
  rintro ⟨h₀,h₁,t,γ,ht,hx,hy,hd,hr,hi,hz⟩
  exact ⟨h₀,h₁,t,γ,⟨ht,hd,hr,hi⟩,hx,hy,hz⟩

end Independent

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `Speissegger.Analytic.Language },
    { module := `Speissegger.Scalar }] {} (level := .private)
  for n in #[``Speissegger.Analytic.planar_analytic, ``Speissegger.Scalar.endpoint_rules] do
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

#print axioms Speissegger.Profiles.present
#print axioms Speissegger.Scalar.endpoint_rules
#print axioms Speissegger.Terminal.Regular.logarithmic_int
#print axioms Speissegger.Terminal.Regular.simple
#print axioms Speissegger.Singular.cover
#print axioms Speissegger.Analytic.analytic_marked_returns
#print axioms Speissegger.Analytic.planar_analytic
