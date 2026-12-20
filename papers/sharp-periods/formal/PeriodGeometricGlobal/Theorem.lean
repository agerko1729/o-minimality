module

public import PeriodGeometricGlobal.Language

@[expose] public section

/-!
# Existence, uniqueness and sharpness for the geometric Gauss–Manin language
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricGlobal

open GeometricPeriods AlgebraicBundle
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (d : ℤ)

open SharpLN.Filtration SharpLN.LN Converse

structure Claims : Prop where
  realized : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (d : ℤ),
    (image P d).shift = d ∧ WeylKatz.Bundle.Global (image P d).F ∧
      RegularSingular (image P d).F ∧ Rational (image P d).F
  comparison : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (d : ℤ) (E : Image P),
    RegularSingular E.F → ∃! b : E.M ≅ (image P d).M, AlgebraicBundleRestriction.Matches (image P d) E b
  sections : ∀ {S X : Schemes.Space} [Smooth S.hom] [Smooth X.hom] {P : Pair S} {Q : Pair X}
    {j : X ⟶ S} (C : GeometricComparison.Compatible P Q j) (d k : ℤ) {U : X.left.Opens} {V : S.left.Opens},
    U ≤ j.left ⁻¹ᵁ V → ∀ s : Γ((image P d).M,V), ∃! t : Γ((image Q k).M,U),
      AlgebraicBundleRestriction.PeriodsAgree C (image P d) (image Q k) s t
  scalar : ∀ d, language d = GeometricScalar.periods
  independent : ∀ d {C : Selection}, GeometricComparison.Choice C → GeometricScalar.language C = language d
  equivalent : ∀ d n (X : Set (RealSpace n)), Def (language d) X ↔ Def GeometricComparison.periods X
  sharp : ∀ d, LocalPeriods.LocalClass.Conclusion (language d)

theorem verified : Claims where
  realized P d := ⟨shift P d,arithmetic P d,regular P d,rational P d⟩
  comparison := @comparison
  sections C d k _ _ h s := pull _ d C k h s
  scalar := eq_scalar
  independent := independent
  equivalent := equivalent
  sharp := estimates

end SharpPeriods.GeometricGlobal
