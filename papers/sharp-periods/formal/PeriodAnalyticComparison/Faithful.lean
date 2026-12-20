module

public import PeriodAnalyticComparison.Homology
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

@[expose] public section

/-!
# Detecting maps between concentrated derived objects by cohomology
-/

namespace SharpPeriods.AnalyticComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison HodgeSheaf AnalyticDR

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
open DerivedCategory
variable {S : Schemes.Space} {B C : Sheaves S} {K L : CochainComplex (Sheaves S) ℤ} {i : ℤ}
theorem single_faithful {a b : (singleFunctor (Sheaves S) i).obj B ⟶ (singleFunctor (Sheaves S) i).obj C}
    (e : (homologyFunctor (Sheaves S) i).map a = (homologyFunctor (Sheaves S) i).map b) : a = b := by
  obtain ⟨f,rfl⟩ := (singleFunctor (Sheaves S) i).map_surjective a
  obtain ⟨g,rfl⟩ := (singleFunctor (Sheaves S) i).map_surjective b
  have hf := NatIso.naturality_1 (singleFunctorCompHomologyFunctorIso (Sheaves S) i) f
  have hg := NatIso.naturality_1 (singleFunctorCompHomologyFunctorIso (Sheaves S) i) g
  dsimp at hf hg
  rw [← hf,← hg,e]

theorem faithful (v : Realization K i C) {a b : Q.obj (placed i B) ⟶ Q.obj K}
    (e : (homologyFunctor (Sheaves S) i).map a = (homologyFunctor (Sheaves S) i).map b) : a = b := by
  apply (cancel_mono v.inv).mp
  apply single_faithful (B := B) (C := C) (i := i)
  rw [Functor.map_comp,Functor.map_comp,e]

theorem derived_square (e : Realization K i B) (e' : Realization L i B) (t : K ⟶ L)
    (h : (inDegree K i e).hom ≫ HomologicalComplex.homologyMap t i = (inDegree L i e').hom) :
    e.hom ≫ Q.map t = e'.hom := by
  apply faithful e'
  let H := homologyFunctor (Sheaves S) i
  let T := homologyFunctorFactors (Sheaves S) i
  let a := (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) i B).symm ≪≫ (T.app (placed i B)).symm
  have u : H.map (Q.map t) ≫ T.hom.app L = T.hom.app K ≫ HomologicalComplex.homologyMap t i := T.hom.naturality t
  change H.map (e.hom ≫ Q.map t) = H.map e'.hom
  apply (cancel_epi a.hom).mp
  apply (cancel_mono (T.hom.app L)).mp
  rw [Functor.map_comp,Category.assoc,Category.assoc,u,Category.assoc]
  have form (J : CochainComplex (Sheaves S) ℤ) (v : Realization J i B) :
      (inDegree J i v).hom = a.hom ≫ H.map v.hom ≫ T.hom.app J :=
    (Category.assoc _ _ _).symm
  erw [form,form,Category.assoc,Category.assoc] at h
  exact h

end
end SharpPeriods.AnalyticComparison
