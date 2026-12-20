module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

@[expose] public section

/-!
# Cohomology of the derived triangle has the snake-lemma connecting map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open CategoryTheory.Pretriangulated CochainComplex

namespace Snake

variable {C : Type*} [Category C] [Abelian C] {A : ShortComplex (CochainComplex C ℤ)}
    (h : A.ShortExact) (i j : ℤ) (he : i+1 = j)

theorem first_sign :
    (HomologicalComplex.homologyFunctor C (up ℤ) 0).shiftMap (mappingCone.triangle A.f).mor₃ i j (by omega) =
      homologyMap (mappingCone.descShortComplex A) i ≫ h.δ i j he := by
  let u := (HomotopyCategory.homologyFunctorFactors C (up ℤ) i).app (mappingCone A.f)
  let v := (HomotopyCategory.homologyFunctorFactors C (up ℤ) j).app A.X₁
  have hz := (homologySequenceδ_quotient_mapTriangle_obj (mappingCone.triangle A.f) i j he).symm.trans
    (mappingCone.homologySequenceδ_triangleh h i j he)
  apply (cancel_mono v.inv).mp
  apply (cancel_epi u.hom).mp
  erw [Category.assoc (homologyMap (mappingCone.descShortComplex A) i)]
  exact hz

variable [HasDerivedCategory C]

abbrev degrees (K : CochainComplex C ℤ) (n : ℤ) :=
  (DerivedCategory.homologyFunctorFactors C n).app K

theorem triangle_sign :
    DerivedCategory.HomologySequence.δ (DerivedCategory.triangleOfSES h) i j he ≫ (degrees A.X₁ j).hom =
      (degrees A.X₃ i).hom ≫ h.δ i j he := by
  let f := mappingCone.descShortComplex A
  let _ := mappingCone.quasiIso_descShortComplex h
  let H := DerivedCategory.homologyFunctor C 0
  let a := (mappingCone.triangle A.f).mor₃
  let b := DerivedCategory.triangleOfSESδ h
  have eq : DerivedCategory.Q.map f ≫ b = ShiftedHom.map a DerivedCategory.Q :=
    DerivedCategory.descShortComplex_triangleOfSESδ h
  have hx : (DerivedCategory.homologyFunctor C i).map (DerivedCategory.Q.map f) ≫ H.shiftMap b i j (by omega) =
      (degrees (mappingCone A.f) i).hom ≫ homologyMap f i ≫ h.δ i j he ≫ (degrees A.X₁ j).inv := by
    change (H.shift i).map _ ≫ _ = _
    erw [← Functor.shiftMap_comp',eq,DerivedCategory.shiftMap_homologyFunctor_map_Q a i j (by omega),first_sign h i j he,
      Category.assoc]
    rfl
  have ht : (DerivedCategory.homologyFunctor C i).map (DerivedCategory.Q.map f) ≫ (degrees A.X₃ i).hom =
      (degrees (mappingCone A.f) i).hom ≫ homologyMap f i :=
    (DerivedCategory.homologyFunctorFactors C i).hom.naturality f
  apply (cancel_epi ((DerivedCategory.homologyFunctor C i).map (DerivedCategory.Q.map f))).mp
  change _ ≫ H.shiftMap b i j (by omega) ≫ _ = _
  erw [reassoc_of% ht,← Category.assoc,hx,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact (Category.assoc _ _ _).symm

end Snake

end SharpPeriods.RelativeBetti.LongExact
