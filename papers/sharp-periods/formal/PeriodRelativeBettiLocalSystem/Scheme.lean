module

public import PeriodRelativeBettiLocalSystem.Sheaf
public import PeriodRelativeBettiRational.Derived

@[expose] public section

/-!
# Rational relative Betti cohomology of a stable complex scheme pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite HomologicalComplex
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {X Y S : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (i : Y ⟶ X)

def tubeCochains : (family p i).tubes.op ⋙ cochainFunctor ℚ ≅
    (Opens.map (Image.map p)).op ⋙ Rational.localComplex (range (Image.map i)) :=
  Functor.isoWhiskerRight (NatIso.op (Image.overTubes p i)) (cochainFunctor ℚ)

def tubeComplex : presheaves (family p i) ≅
    (Rational.directN (Image.map p)).obj (Rational.pre (range (Image.map i))) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => Functor.isoWhiskerRight (tubeCochains p i) (HomologicalComplex.eval Rational.ModQ Rational.sh n))
    (fun j k _ => NatTrans.ext (funext fun U => ((tubeCochains p i).hom.app U).comm j k))

def tubeSheaves : sheaves (family p i) ≅ Rational.model p i :=
  (Rational.sheafN (Image.space S)).mapIso (tubeComplex p i)

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  (k : ℕ) (h : Local.Stable (family p i))

/-- The rational direct image on a stable base is the sheaf of
flat fields taking rational values on integral homology classes. -/
def rational : Rational.higher p i k ≅ localSystem (family p i) k :=
  Rational.schemeCohomology p i k ≪≫ (homologyFunctor (CategoryTheory.Sheaf (Rational.J (Image.space S)) Rational.ModQ) Rational.sh k).mapIso (tubeSheaves p i).symm ≪≫
    cohomologySheaf (family p i) k h (contracts_scheme S)

def rationalStalk (x : Image.space S) : (Rational.higher p i k).presheaf.stalk x ≃ₗ[ℚ]
    values (family p i) k x :=
  ((Rational.inc _ ⋙ TopCat.Presheaf.stalkFunctor Rational.ModQ x).mapIso (rational p i k h)).toLinearEquiv.trans
    (fiberIso _ _ h (contracts_scheme S) x)

def fiber (x : Image.space S) : (Rational.higher p i k).presheaf.stalk x ≃ₗ[ℚ]
    cohom ℚ ((family p i).pair x) k :=
  (rationalStalk p i k h x).trans ((LinearEquiv.ofInjective _ (Scalar.injective _ _)).symm.trans
    (Scalar.identify ℚ _ k).symm)

include h in
theorem finite_stalk (x : Image.space S) : FiniteDimensional ℚ ((Rational.higher p i k).presheaf.stalk x) := by
  let _ := finite_fibers p i k x
  let _ := Scalar.rational_finite ((family p i).pair x) k
  exact (fiber p i k h x).symm.finiteDimensional

end SharpPeriods.RelativeBetti.LocalSystem
