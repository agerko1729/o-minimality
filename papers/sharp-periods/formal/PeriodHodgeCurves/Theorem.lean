module

public import PeriodHodgeCurves.Mixed
public import PeriodHodgeCurves.Punctures

@[expose] public section

/-!
# A boundary criterion equivalent to algebraic mixed comparison
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open GeometricPeriods PerversePeriods HodgeCoordinates RationalEtale
open scoped AffineRings

structure Claims : Prop where
  projective : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] {n : ℕ} {t : Fin n → R}
    {ι : Type} [Fintype ι] (p : Pt R → ι → ℂ) {d : Fin n → Derivation ℂ R R},
      Variation.Coordinates t d → ∀ E : AffineRings.Affine R,Holomorphic p t → Nonzero p →
      ∀ T : Table t,(Regular p ↔ Extends p T) ∧ (Defined p E ↔ Extends p T)
  lifts : ∀ {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
    {ι : Type} (p : Pt R → ι → ℂ) (T : Table t) (D : Atlas T),Extends p T ↔ Along p T D
  subspaces : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W : HodgeWeights.Flag P),
    Test D W ↔ ∃ Y,HodgeWeights.Realizes D W Y
  mixed : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
    (T : MixedFlags.System P l k) (A B : Realization P d),Conditions T A ↔ ∃ Y,MixedLanguage.extract B Y = T

theorem verified : Claims where
  projective p _ ht E h hp T := criterion p ht E h hp T
  lifts := @tests
  subspaces := @subbundle
  mixed := @mixed

end SharpPeriods.HodgeCurves
