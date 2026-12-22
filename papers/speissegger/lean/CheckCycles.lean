module

public import Speissegger.Cycles
meta import Lean.Util.FoldConsts

/-!
# Literal checks on isolated fixed points and the return equation

The environment traversal adapts Alex Gerko's Hilbert16
and Dulac audits, copyright 2026 Alex Gerko, 0BSD.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Assembly Speissegger.Cycles Speissegger.Frechet
open DulacOmin
set_option autoImplicit false

namespace Independent

example (X : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) :
    IsPeriodicOrbit X C ↔ ∃ η : ℝ → ℝ × ℝ, (∀ t, HasDerivAt η (X (η t)) t) ∧
      (∃ T > (0:ℝ), ∀ t, η (t+T) = η t) ∧ (∃ s t, η s ≠ η t) ∧ range η = C := Iff.rfl

example (X : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) :
    IsLimitCycle X C ↔ IsPeriodicOrbit X C ∧ ∃ U, IsOpen U ∧ C ⊆ U ∧
      ∀ D, IsPeriodicOrbit X D → D ⊆ U → D = C := Iff.rfl

example (d : ℕ) : Detection (coefficientField d) univ univ ∧
    ScalarDetection (coefficientField d) univ univ := cycle_detection.2.2 d

/-- The section family works for all parameters, including those
where the field vanishes on a continuum. -/
example (m : ℕ) (V : (Fin m → ℝ) × (ℝ × ℝ) → ℝ × ℝ) (B : Set (Fin m → ℝ))
    (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    ∃ (n : ℕ) (W : Fin n → Set ((Fin m → ℝ) × (ℝ × ℝ))) (G : Fin n → Set ((Fin m → ℝ) × ℝ × ℝ)),
      (∀ i, DulacOmin.Named.Names Speissegger.Analytic.realLanguage (G i)) ∧
      (∀ a ∈ B, ∀ C, IsPeriodicOrbit (fun z => V (a,z)) C → C ⊆ Metric.ball 0 1 →
        ∃ i, ∃ x ∈ C, (a,x) ∈ W i) ∧
      (∀ i a u, ((a,u,u) ∈ G i ∧ ∀ᶠ v in 𝓝 u, (a,v,v) ∈ G i → v = u) ↔
        ∃ x, (a,x) ∈ W i ∧ x.1 = u ∧ ∃ C, IsLimitCycle (fun z => V (a,z)) C ∧
          C ⊆ Metric.ball 0 1 ∧ x ∈ C) ∧
      ∀ i a u v, (a,u,v) ∈ G i ↔ ∃ (T : ℝ) (η : ℝ → ℝ × ℝ),
        0 < T ∧ (η 0).1 = u ∧ (η T).1 = v ∧ (a,η 0) ∈ W i ∧ (a,η T) ∈ W i ∧
        (∀ t ∈ Icc 0 T, HasDerivAt η (V (a,η t)) t) ∧
        (∀ t ∈ Icc 0 T, V (a,η t) ≠ 0) ∧ ∀ t ∈ Ioo 0 T, η t ∈ Metric.ball 0 1 ∧ (a,η t) ∉ W i := by
  obtain ⟨K,hK,h⟩ := (cycle_detection.2.1 _ V B hB hb ha).2
  refine ⟨K.count,K.W,K.scalar,fun i => (h i).1,fun a ha C hC hs => K.hits a ha C hC hs,?_,?_⟩
  · intro i a u
    change IsolatedFixed (K.scalar i) a u ↔ _
    rw [(h i).2.2.2]
    constructor
    · rintro ⟨x,⟨hw,_,C,hC,hs,hx,_⟩,he⟩
      exact ⟨x,hw,he,C,hC,hs,hx⟩
    rintro ⟨x,hw,he,C,hC,hs,hx⟩
    exact ⟨x,⟨hw,(K.inside i hw).1,C,hC,hs,hx,hx⟩,he⟩
  intro i a u v
  rw [K.scalar_iff]
  constructor
  · rintro ⟨x,y,⟨hx,hy,T,η,h,h₀,h₁⟩,hu,hv⟩
    exact ⟨T,η,h.lt,h₀.symm ▸ hu,h₁.symm ▸ hv,h₀.symm ▸ hx,h₁.symm ▸ hy,h.deriv,h.regular,h.inside⟩
  rintro ⟨T,η,hT,hu,hv,hx,hy,hd,hr,hi⟩
  exact ⟨η 0,η T,⟨hx,hy,T,η,⟨hT,hd,hr,hi⟩,rfl,rfl⟩,hu,hv⟩

end Independent

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `Speissegger.Cycles }] {} (level := .private)
  for n in #[``Speissegger.Cycles.cycle_detection] do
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
  let excluded := #[``Hilbert16.theoremA, ``Hilbert16.H_finite, ``Hilbert16.ODE.uniform,
    ``DulacOmin.Returns.cycle_bound, ``DulacOmin.Returns.degree_bound]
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

#print axioms Speissegger.Cycles.analytic_loopArcs
#print axioms Speissegger.Cycles.polynomial_loopArcs
#print axioms Speissegger.Cycles.separate_iff
#print axioms Speissegger.Cycles.cycle_detection
