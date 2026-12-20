module

public import PeriodRelativeBettiCoefficients.Positive
public import PeriodRelativeBettiLocal.Realization
public import PeriodRelativeBettiCoefficients.Tube
public import PeriodRelativeBettiCoefficients.Sheaves
public import PeriodRelativeBettiCoefficients.Fields

@[expose] public section

/-!
# Compatibility of the direct-image comparison with the inclusion of rational cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite AlgebraicGeometry
open Rational (ModC ModQ preExc preExcN complexN sheafN complexify commuteExc commuteExcN adjunction)
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {X Y S : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (i : Y ⟶ X)

local notation "T" => Image.space S
local notation "F" => family p i

theorem pre_compatible :
    (preExcN T).map (LocalSystem.tubeComplex p i).hom ≫ Rational.preCompare p i =
      coefficients F ≫ (Image.tubeComplex p i).hom := by
  refine HomologicalComplex.Hom.ext (funext fun n => NatTrans.ext (funext fun W => ?_))
  exact Rational.coef_comm _ n ((Image.overTubes p i).hom.app W.unop)

theorem compatible :
    (complexN T).map (LocalSystem.tubeSheaves p i).hom ≫ Rational.compare p i =
      changed F ≫ (Image.tubeSheaves p i).hom := by
  let x := (LocalSystem.tubeComplex p i).hom
  let z := (Image.tubeComplex p i).hom
  let t := (commuteExc T).hom
  let a := (commuteExcN T (LocalSystem.presheaves F)).hom
  let b := (commuteExcN T (Rational.neighborhoods p i)).hom
  have h : (complexN T).map ((sheafN T).map x) ≫ b = a ≫ (Image.sheafN T).map ((preExcN T).map x) :=
    HomologicalComplex.Hom.ext (funext fun n => t.naturality (x.f n))
  change (complexN T).map ((sheafN T).map x) ≫ b ≫ (Image.sheafN T).map (Rational.preCompare p i) =
    (a ≫ (Image.sheafN T).map (coefficients F)) ≫ (Image.sheafN T).map z
  erw [reassoc_of% h,Category.assoc,← Functor.map_comp,← Functor.map_comp,pre_compatible]

variable (k : ℕ)

def fromQ := (homologyFunctor _ Rational.sh k).mapIso (LocalSystem.tubeSheaves p i)
def fromC := (homologyFunctor _ Rational.sh k).mapIso (Image.tubeSheaves p i)

theorem compatible_homology :
    (complexify T).map (fromQ p i k).hom ≫ (Rational.complexHomology T (Rational.model p i) k).inv ≫
      homologyMap (Rational.compare p i) k =
    onSheaves F k ≫ (fromC p i k).hom :=
  cube (complexify T) (LocalSystem.tubeSheaves p i).hom (Image.tubeSheaves p i).hom
    (changed F) (Rational.compare p i) (compatible p i) k

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]

def localQ := Rational.schemeCohomology p i k ≪≫ (fromQ p i k).symm

theorem through :
    (Rational.compareHigher p i k).hom ≫ (Image.schemeCohomology p i k).hom =
      (complexify T).map (localQ p i k).hom ≫ onSheaves F k :=
  before (complexify T) (Rational.schemeCohomology p i k) (fromQ p i k) (Image.schemeCohomology p i k)
    (fromC p i k) (Rational.higherC p i k) (Rational.complexHomology T (Rational.model p i) k).inv
    (homologyMap (Rational.compare p i) k) (onSheaves F k) (tube p i k) (compatible_homology p i k)

/-- The square uses the complexification of the rational singular cochain map. -/
theorem commutes (h : Local.Stable (family p i)) :
    (Rational.compareHigher p i k).hom ≫ (Local.localSystem p i k h).hom =
      (complexify T).map (LocalSystem.rational p i k h).hom ≫ extendFields F k := by
  let c := contracts_scheme S
  have eq : (LocalSystem.rational p i k h).hom =
      (localQ p i k).hom ≫ (LocalSystem.neighborhood F k).hom ≫ (LocalSystem.neighborhoodIso F k h c).hom :=
    (Category.assoc _ _ _).symm
  rw [eq]
  exact combine (complexify T) (localQ p i k).hom (LocalSystem.neighborhood F k).hom
    (LocalSystem.neighborhoodIso F k h c).hom (Rational.compareHigher p i k).hom (onSheaves F k)
    ((commuteExc T).hom.app (LocalSystem.localCohomology k F)) (extendFields F k)
    (Image.schemeCohomology p i k).hom ((F).neighborhood k).hom
    ((Image.sheafify T).map (onCohomology F k)) (Local.neighborhoodIso F k h c).hom (through p i k)
    (neighborhoods F k) (on_fields F k h c)

def into : Rational.higher p i k ⟶ (Rational.forget T).obj (Image.cohomology p i k) :=
  (adjunction T).homEquiv _ _ (Rational.compareHigher p i k).hom

theorem on_rational (h : Local.Stable (family p i)) :
    into p i k ≫ (Rational.forget T).map (Local.localSystem p i k h).hom =
      (LocalSystem.rational p i k h).hom ≫ inclusion F k :=
  mate (complexify T) (adjunction T) (Rational.compareHigher p i k).hom (inclusion F k)
    (LocalSystem.rational p i k h).hom (Local.localSystem p i k h).hom (commutes p i k h)

end SharpPeriods.RelativeBetti.Coefficients
