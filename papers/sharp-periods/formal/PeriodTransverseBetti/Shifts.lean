module

public import PeriodTransverseBetti.Realization

@[expose] public section

/-!
# Normalized nearby cycles of a shifted local system
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Derived inverse image on bounded below complexes
-/

section n0exactD

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
variable (f : X ⟶ Y)
abbrev inverseD := (back f).rightDerivedFunctorPlus
abbrev inverseC := (back f).mapCochainComplexPlus
abbrev inverseUnit := (back f).rightDerivedFunctorPlusUnit

theorem quasi_pull {K L : DerivedImage.Complex Y} (v : K ⟶ L) (h : CochainComplex.Plus.quasiIso _ v) :
    CochainComplex.Plus.quasiIso _ ((inverseC f).map v) := by
  have _ : IsIso (DerivedCategory.Q.map v.hom) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((CochainComplex.Plus.quasiIso_iff _ _).mp h)
  have e := (back f).mapDerivedCategoryFactors_hom_naturality v.hom
  apply (CochainComplex.Plus.quasiIso_iff _ _).mpr
  refine (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp ?_
  exact IsIso.of_isIso_fac_left e.symm

theorem inverse_iso (K : DerivedImage.Complex Y) : IsIso ((inverseUnit f).app K) := by
  obtain ⟨n,hn⟩ := K.property
  have := hn
  obtain ⟨I,_,a,ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let L := (InjectiveObject.ι (Sh Y)).mapCochainComplexPlus.obj I
  have _ : IsIso ((inverseUnit f).app L) := inferInstance
  have _ := q_iso a ha
  have _ := q_iso ((inverseC f).map a) (quasi_pull f a ha)
  have e : (inverseUnit f).app K ≫ (inverseD f).map ((Q Y).map a) =
      (Q X).map ((inverseC f).map a) ≫ (inverseUnit f).app L := ((inverseUnit f).naturality a).symm
  exact IsIso.of_isIso_fac_right e

def pullSingle (A : Sh Y) :
    (inverseD f).obj ((DerivedCategory.Plus.singleFunctor (Sh Y) 0).obj A) ≅
      (DerivedCategory.Plus.singleFunctor (Sh X) 0).obj ((back f).obj A) := by
  have _ := inverse_iso f (single A)
  let e := (HomologicalComplex.singleMapHomologicalComplex (back f) (.up ℤ) 0).app A
  exact (asIso ((inverseUnit f).app (single A))).symm ≪≫
    toPlus (K := (inverseC f).obj (single A)) (L := single ((back f).obj A)) (DerivedCategory.Q.mapIso e)

end n0exactD

/-!
## Normalized nearby cycles of a shifted local system
-/

section n0psi

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
variable {Z : TopCat.{0}} (g : Y → ℂ) (i : Z ⟶ Y) (A : Sh Y)
abbrev finish := R (normal g) ⋙ DerivedCategory.Plus.ι ⋙ (back i).mapDerivedCategory
abbrev psi := inverseD (normal g) ⋙ finish g i
abbrev normalize := psi g i ⋙ shiftFunctor (derived Z) (-1 : ℤ)
abbrev singleD (Y : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (Sh Y) 0
abbrev shifted (Y : TopCat.{0}) (d : ℤ) := singleD Y ⋙ shiftFunctor (Derived Y) d

def psiSingle : (psi g i).obj ((singleD Y).obj A) ≅ (nearby g i).obj A :=
  (finish g i).mapIso (pullSingle (normal g) A)
def index (d : ℤ) : (normalize g i).obj ((shifted Y d).obj A) ≅
    (shiftFunctor (derived Z) (d-1)).obj ((nearby g i).obj A) := by
  let W := (singleD Y).obj A
  let e := ((psi g i).commShiftIso d).app W
  let t := (shiftFunctorAdd' (derived Z) d (-1) (d-1) (sub_eq_add_neg _ _).symm).app ((psi g i).obj W)
  exact (shiftFunctor (derived Z) (-1 : ℤ)).mapIso e ≪≫ t.symm ≪≫ (shiftFunctor _ (d-1)).mapIso (psiSingle g i A)

def perverse (d : ℤ) (t : SmoothAlong g i) (h : Local i A) :
    (normalize g i).obj ((shifted Y d).obj A) ≅
    (shiftFunctor (derived Z) (d-1)).obj ((placed Z).obj ((back i).obj A)) :=
  index g i A d ≪≫ (shiftFunctor _ (d-1)).mapIso (@asIso _ _ _ _ _ (smooth g i A t h).1).symm

end n0psi

end
end SharpPeriods.TransverseBetti
