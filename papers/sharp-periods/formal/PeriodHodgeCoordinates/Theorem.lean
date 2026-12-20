module

public import PeriodHodgeCoordinates.Regular

@[expose] public section

/-!
# Algebraization of definable projective coordinates
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalFunctions RationalEtale
open scoped AffineRings

structure Claims : Prop where
  line : ∀ {s : Finset ℂ} {f : ℂ → ℂ}, Converse.Def Boxes.Leaves (CurveComparison.Graph s f) →
    (∀ z ∉ s,MeromorphicAt f z) → ∃ p q : Polynomial ℂ,q ≠ 0 ∧ ∀ z,q.eval z * f z = p.eval z
  generic : ∀ k (f : V k → ℂ), OnLines univ f → Fraction f
  order : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] {n : ℕ}
    {t : Fin n → R} {d : Fin n → Derivation ℂ R R}, Variation.Coordinates t d →
    ∀ {x : Pt R} (u : RationalSections.Local t x) (k : ℕ) (a : R),
    a ∈ m x ^ k ↔ Jet k (image u a)
  division : ∀ {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
    {x : Pt R} (u : RationalSections.Local t x) {d : Fin n → Derivation ℂ R R}
    [Algebra.Smooth ℂ R],Variation.Coordinates t d →
    ∀ {a b : R} {g : V n → ℂ},AnalyticAt ℂ g (coords t x) →
    (∀ᶠ y in 𝓝 (coords t x),u.g y b * g y = u.g y a) → ∃ c e : R,x e ≠ 0 ∧ e*a = b*c
  projective : ∀ {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
    {ι : Type} (p : Pt R → ι → ℂ) [Algebra.Smooth ℂ R] [Fintype ι] {d : Fin n → Derivation ℂ R R},
    Variation.Coordinates t d → ∀ {E : AffineRings.Affine R},Defined p E → Holomorphic p t → Regular p

theorem verified : Claims where
  line := @HodgeCoordinates.line
  generic := separate
  order ht _ u k _ := ⟨vanishes u k,detects u ht k⟩
  division := @division
  projective := @regular

end SharpPeriods.HodgeCoordinates
