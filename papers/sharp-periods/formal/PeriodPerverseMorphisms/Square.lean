module

public import PeriodPerverseMorphisms.Single

@[expose] public section

/-!
# The derived square for the morphism induced on ordinary cohomology sheaves
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom]
  {M N : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  {F : Connection M} {G : Connection N} {f : M ⟶ N}
open AnalyticDR DerivedCategory

open HodgeSheaf
variable {C E : Sheaves S} {d : ℤ}

variable (v : Realizes F C d) (w : Realizes G E d) (f : Flat F G)

private theorem cancel {α : Type*} [Category α] {A B X Y U V R T : α}
    (i : A ≅ X) (j : B ≅ Y) (a : X ⟶ U) (b : Y ⟶ V) (g : X ⟶ Y) (h : U ⟶ V)
    (x : U ≅ R) (y : V ≅ T) (u : A ⟶ B)
    (e : i.hom ≫ g = u ≫ j.hom)
    (m : u ≫ (j.hom ≫ b ≫ y.hom) = (i.hom ≫ a ≫ x.hom) ≫ (x.inv ≫ h ≫ y.hom)) :
    g ≫ b = a ≫ h := by
  apply (cancel_epi i.hom).mp
  apply (cancel_mono y.hom).mp
  simp only [Category.assoc,Iso.hom_inv_id_assoc] at m
  simp only [Category.assoc,reassoc_of% e,m]

theorem ordinary :
    (derivedSheaf 0).map (cohomology v w f) ≫ (unshift G w).hom = (unshift F v).hom ≫ deRham f := by
  apply AnalyticComparison.faithful (unshift G w)
  rw [Functor.map_comp,Functor.map_comp]
  have m := acts v w f
  rw [normalized,normalized,← onSol_eq] at m
  exact cancel (unit C) (unit E) _ _ _ _ (asSol F) (asSol G) _ (unit_natural (cohomology v w f)) m

theorem shifted :
    (shiftFunctor _ d).map ((derivedSheaf 0).map (cohomology v w f)) ≫ w.hom =
      v.hom ≫ (shiftFunctor _ d).map (deRham f) := by
  have e := congrArg (shiftFunctor _ d).map (ordinary v w f)
  rw [Functor.map_comp,Functor.map_comp] at e
  exact (congrArg (_ ≫ ·) (undo G w).symm).trans (e.trans (congrArg (· ≫ _) (undo F v)))

end SharpPeriods.PerverseMorphisms
