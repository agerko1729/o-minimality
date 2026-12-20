module

public import PeriodAnalyticComparison.Derived
public import PeriodAnalyticComparison.Isomorphism
public import PeriodRelativeBettiRational.Compare

@[expose] public section

/-!
# Complexification of the rational relative cohomology sheaf
-/

namespace SharpPeriods.AnalyticComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison HodgeSheaf AnalyticDR

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
abbrev betti : Sheaves S :=
  (RelativeBetti.Rational.complexify (RelativeBetti.Image.space S)).obj (RelativeBetti.Rational.higher P.p P.i P.degree)

def compareQ : betti P ≅ P.cohom := RelativeBetti.Rational.compareHigher P.p P.i P.degree

variable {P} {D E : Image P} {A : D.M ≅ E.M} (h : IsComparison E D A)

def deRham : complex D.F ≅ complex E.F := chainIso A h.2.1 h.2.2

def lift (d : ℤ) (D : Image P) : AnalyticDR.Realizes D.F (betti P) d :=
  (shiftFunctor _ d).mapIso ((derivedSheaf 0).mapIso (compareQ P) ≪≫ unshift D.F D.comparison)

theorem rational (d : ℤ) :
    lift d D ≪≫ (shiftFunctor _ d).mapIso (DerivedCategory.Q.mapIso (deRham h)) = lift d E := by
  have hu : ((derivedSheaf 0).mapIso (compareQ P) ≪≫ unshift D.F D.comparison) ≪≫
      DerivedCategory.Q.mapIso (deRham h) = (derivedSheaf 0).mapIso (compareQ P) ≪≫ unshift E.F E.comparison := by
    apply Iso.ext
    change ((derivedSheaf 0).map (compareQ P).hom ≫ (unshift D.F D.comparison).hom) ≫
      DerivedCategory.Q.map (chain h.2.1) = _
    erw [Category.assoc,derived h]
    rfl
  exact ((shiftFunctor _ d).mapIso_trans _ _).symm.trans (congrArg (shiftFunctor _ d).mapIso hu)

end
end SharpPeriods.AnalyticComparison
