module

public import Speissegger.SphereCycles
meta import Lean.Util.FoldConsts

/-!
# Literal checks on isolated fixed points and the return equation

The environment traversal adapts Alex Gerko's Hilbert16
and Dulac audits, copyright 2026 Alex Gerko, 0BSD.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge DulacOmin Speissegger.Sphere
open Speissegger.SphereCycles
set_option autoImplicit false

namespace Independent

example (X : Space → Space) (C : Set Space) :
    Orbit X C ↔
      (∃ η : ℝ → (ℝ × ℝ) × ℝ, (∀ t, HasDerivAt η (X (η t)) t) ∧
        (∃ T > (0:ℝ), ∀ t, η (t+T) = η t) ∧ (∃ s t, η s ≠ η t) ∧ range η = C) ∧
      ∀ x ∈ C, x.1.1*x.1.1+x.1.2*x.1.2+x.2*x.2 = 1 := Iff.rfl

example (X : Space → Space) (C : Set Space) :
    Limit X C ↔ Orbit X C ∧ ∃ U : Set Space, IsOpen U ∧ C ⊆ U ∧
      ∀ D, (IsPeriodicOrbit X D ∧ D ⊆ globe) → D ⊆ U → D = C := Iff.rfl

example (d : ℕ) : Detection (Poincare.field d) univ ∧ LoopTests (Poincare.field d) univ :=
  spherical_detection.2.2.1 d

example (m : ℕ) (V : (Fin m → ℝ) × Space → Space) (B : Set (Fin m → ℝ))
    (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : Intrinsic B V) (ht : ∀ a ∈ B, Tangent (fun x => V (a,x))) :
    ∃ (F : Finset Space) (k : ℕ) (W : Fin k → Space → Set ((Fin m → ℝ) × Space))
      (G : Fin k → Space → Set ((Fin m → ℝ) × ℝ × ℝ)),
      (↑F : Set Space) ⊆ globe ∧
      (∀ a ∈ B, ∀ C, Orbit (fun x => V (a,x)) C → ∃ n ∈ F, pole n ∉ C ∧ ∃ i, ∃ x ∈ C, (a,x) ∈ W i n) ∧
      ∀ n ∈ F, ∀ i, DulacOmin.Named.Names Speissegger.Analytic.realLanguage (G i n) ∧
        (∀ a u, ((a,u,u) ∈ G i n ∧ ∀ᶠ v in 𝓝 u, (a,v,v) ∈ G i n → v = u) ↔
          ∃ x : Plane, x.1 = u ∧ (a,paint n x) ∈ W i n ∧ ∃ C, Limit (fun x => V (a,x)) C ∧
            pole n ∉ C ∧ paint n x ∈ C) ∧
        ∀ a u v, (a,u,v) ∈ G i n ↔ ∃ (x y : Plane) (T : ℝ) (η : ℝ → Space),
          0 < T ∧ x.1 = u ∧ y.1 = v ∧ η 0 = paint n x ∧ η T = paint n y ∧
          (a,η 0) ∈ W i n ∧ (a,η T) ∈ W i n ∧ (∀ t ∈ Icc 0 T, η t ∈ globe) ∧
          (∀ t ∈ Icc 0 T, HasDerivAt η (V (a,η t)) t) ∧ (∀ t ∈ Icc 0 T, V (a,η t) ≠ 0) ∧
          ∀ t ∈ Ioo 0 T, η t ≠ pole n ∧ (a,η t) ∉ W i n := by
  obtain ⟨F,K,hF,hr,hh⟩ := (spherical_detection.2.1 _ V B hB hb ha ht).1.finiteSections
  refine ⟨F,K.count,Sections.wall K,Sections.scalarMap K,hF,hh,fun n hn i => ?_⟩
  obtain ⟨_,_,hname,_,_,hgraph,_,hfixed,_⟩ := hr n hn i
  refine ⟨hname,hfixed,fun a u v => ?_⟩
  rw [hgraph]
  constructor
  · rintro ⟨x,y,⟨hx,hy,T,η,h,h₀,h₁⟩,hu,hv⟩
    exact ⟨x,y,T,η,h.lt,hu,hv,h₀,h₁,h₀.symm ▸ hx,h₁.symm ▸ hy,h.surface,h.deriv,h.regular,
      fun t ht => ⟨(h.inside t ht).1.2,(h.inside t ht).2⟩⟩
  rintro ⟨x,y,T,η,hT,hu,hv,h₀,h₁,hx,hy,hs,hd,hr,hi⟩
  exact ⟨x,y,⟨h₀ ▸ hx,h₁ ▸ hy,T,η,⟨hT,hd,hr,
    fun t ht => ⟨⟨hs t (Ioo_subset_Icc_self ht),(hi t ht).1⟩,(hi t ht).2⟩,hs⟩,h₀,h₁⟩,hu,hv⟩

example (X : Space → Space) (x : Space) (η γ : ℝ → Space) (T ε : ℝ) (h : Circuit X x η T)
    (hc : ContinuousOn γ (Icc 0 1)) (hg : MapsTo γ (Icc 0 1) globe) :
    Close Gauge.chordal γ η T ε ↔ Speissegger.Frechet.distance
      (Gauge.chordal.φ ∘ γ) (Gauge.chordal.φ ∘ η ∘ Speissegger.Frechet.linear 0 T) < ε :=
  measured_distance h.seg.lt hc hg (fun t ht => (h.seg.deriv t ht).continuousAt.continuousWithinAt) h.seg.surface

end Independent

open Lean Elab Command


run_cmd do
  let env ← importModules #[{ module := `Speissegger.SphereCycles }] {} (level := .private)
  for n in #[``Speissegger.SphereCycles.spherical_detection] do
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

#print axioms Speissegger.SphereCycles.finite_frames
#print axioms Speissegger.SphereCycles.System.oriented
#print axioms Speissegger.SphereCycles.analytic_local
#print axioms Speissegger.SphereCycles.spherical_detection
