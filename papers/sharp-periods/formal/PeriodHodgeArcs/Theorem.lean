module

public import PeriodHodgeArcs.Variation
public import PeriodHodgeArcs.Closure

@[expose] public section

/-!
# Algebraic mixed comparison is equivalent to holomorphic extension on meromorphic arcs
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open GeometricPeriods PerversePeriods HodgeCoordinates RationalEtale
open scoped AffineRings

theorem generators {R : Type} [CommRing R] [Algebra ℂ R] (x : ℂ → Pt R)
    (I : Set R) (hI : Algebra.adjoin ℂ I = ⊤) :
    Arc x ↔ ∀ i ∈ I,MeromorphicAt (fun z => x z i) 0 := by
  refine ⟨fun h i _ => h i,fun h i => ?_⟩
  have hi : i ∈ Algebra.adjoin ℂ I := by rw [hI]; trivial
  induction hi using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap a =>
    simp only [AlgHom.commutes]
    exact analyticAt_const.meromorphicAt
  | add a b _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul a b _ _ ha hb =>
    simp only [map_mul]
    exact ha.mul hb

structure Claims : Prop where
  generators : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (x : ℂ → Pt R) (I : Set R),
    Algebra.adjoin ℂ I = ⊤ → (Arc x ↔ ∀ i ∈ I,MeromorphicAt (fun z => x z i) 0)
  projective : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] {n : ℕ} {t : Fin n → R}
    {ι : Type} [Fintype ι] (p : Pt R → ι → ℂ) {d : Fin n → Derivation ℂ R R},
      Variation.Coordinates t d → ∀ E : AffineRings.Affine R,Holomorphic p t → HodgeCurves.Nonzero p →
      (Regular p ↔ HolomorphicExtension p) ∧ (Defined p E ↔ HolomorphicExtension p) ∧
      (HolomorphicExtension p ↔ Extends p)
  closure : ∀ {R : Type} [CommRing R] [Algebra ℂ R] {ι : Type} [Fintype ι]
    (p : Pt R → ι → ℂ) {r : ℕ} (b : Fin r → R),HodgeCurves.Nonzero p → OnClosure p b → HolomorphicExtension p
  subspaces : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W : HodgeWeights.Flag P),
    Test D W ↔ ∃ Y,HodgeWeights.Realizes D W Y
  mixed : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
    (T : MixedFlags.System P l k) (A B : Realization P d),Conditions T A ↔ ∃ Y,MixedLanguage.extract B Y = T
  recovery : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
    (T : MixedFlags.System P l k) (A : Realization P d) (h : Conditions T A),
      MixedEquivalence.read (MixedEquivalence.realize (variation T A h)) = variation T A h

theorem verified : Claims where
  generators := @generators
  projective p _ ht E h hp := ⟨(algebraic p ht E h hp).1,(algebraic p ht E h hp).2,meromorphic p hp⟩
  closure p _ b := closure_test p b
  recovery := @image
  subspaces := @subbundle
  mixed := @mixed

end SharpPeriods.HodgeArcs
