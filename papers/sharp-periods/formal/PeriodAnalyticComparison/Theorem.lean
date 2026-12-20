module

public import PeriodAnalyticComparison.Recovery

@[expose] public section

/-!
# Derived comparison of two regular realizations
-/

namespace SharpPeriods.AnalyticComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison HodgeSheaf AnalyticDR

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
variable {P} (D E : Image P)

def Compatible (A : D.M ≅ E.M) : Prop :=
  ∃ h : IsComparison E D A,
    (sheafIso D.F D.comparison).hom ≫ solutionMap h.2.1 = (sheafIso E.F E.comparison).hom ∧
    D.comparison.hom ≫ (shiftFunctor _ D.shift).map (DerivedCategory.Q.map (deRham h).hom) =
      (shiftFunctor _ D.shift).map (unshift E.F E.comparison).hom ∧
    ∀ d : ℤ, lift d D ≪≫ (shiftFunctor _ d).mapIso (DerivedCategory.Q.mapIso (deRham h)) = lift d E

theorem compatible (A : D.M ≅ E.M) (h : IsComparison E D A) : Compatible D E A :=
  ⟨h,solution_square h.1.1 h.2.1,original h,rational h⟩

theorem regular (he : AlgebraicBundle.Rational E.F) (hd : RegularSingular D.F) :
    ∃! A : D.M ≅ E.M, Compatible D E A := by
  obtain ⟨A,h,u⟩ := GeometricComparison.unique E D he hd
  exact ⟨A,compatible D E A h,fun T hT => u T hT.choose⟩

structure Claims : Prop where
  realizes : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P) (A : D.M ≅ E.M),
    IsComparison E D A → Compatible D E A
  unique : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P),
    AlgebraicBundle.Rational E.F → RegularSingular D.F → ∃! A : D.M ≅ E.M, Compatible D E A
  detects : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P) (f : D.M ⟶ E.M)
    (hf : RationalMorphism.Flat E.F D.F f),
    (unshift D.F D.comparison).hom ≫ DerivedCategory.Q.map (chain hf) = (unshift E.F E.comparison).hom ↔
      Matches E D f

theorem verified : Claims := ⟨compatible,regular,fun _ _ _ h => derived_iff h⟩

end
end SharpPeriods.AnalyticComparison
