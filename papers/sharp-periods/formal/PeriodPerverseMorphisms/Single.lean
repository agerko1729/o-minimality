module

public import PeriodPerverseMorphisms.Derived

@[expose] public section

/-!
# Naturality of normalization of the derived comparison in degree zero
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

def unit (C : Sheaves S) : C ≅ (H₀ S).obj (Q.obj (placed 0 C)) :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C).symm ≪≫
  ((homologyFunctorFactors _ 0).app (placed 0 C)).symm

omit [Smooth S.hom] in
theorem unit_natural (k : C ⟶ E) :
    (unit C).hom ≫ (H₀ S).map ((derivedSheaf 0).map k) = k ≫ (unit E).hom := by
  let L := HomologicalComplex.single (Sheaves S) (ComplexShape.up ℤ) 0
  let T := homologyFunctorFactors (Sheaves S) 0
  have z : T.inv.app (L.obj C) ≫ (H₀ S).map ((derivedSheaf 0).map k) =
      HomologicalComplex.homologyMap (L.map k) 0 ≫ T.inv.app (L.obj E) := (T.inv.naturality (L.map k)).symm
  have u := HomologicalComplex.singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) 0 k
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) z).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ T.inv.app (L.obj E)) u).trans (Category.assoc _ _ _))))

variable (v : Realizes F C d) (w : Realizes G E d)

private theorem regroup {α : Type*} [Category α] {X Y Z W T U : α}
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) (d : W ⟶ T) (e : T ⟶ U) :
    (a ≫ b ≫ c ≫ d) ≫ e = (a ≫ b) ≫ c ≫ d ≫ e := by simp only [Category.assoc]

theorem normalized : (sheafIso F v).hom =
    (unit C).hom ≫ (H₀ S).map (unshift F v).hom ≫ (asSol F).hom := by
  let t := (homologyFunctorFactors (Sheaves S) 0)
  let j := (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C).inv
  change (j ≫ t.inv.app _ ≫ (H₀ S).map _ ≫ t.hom.app _) ≫ (homology F).hom =
    (j ≫ t.inv.app _) ≫ (H₀ S).map _ ≫ t.hom.app _ ≫ (homology F).hom
  exact regroup _ _ _ _ _

def cohomology (f : Flat F G) : C ⟶ E :=
  (sheafIso F v).hom ≫ solutionMap f.property ≫ (sheafIso G w).inv

theorem acts (f : Flat F G) :
    cohomology v w f ≫ (sheafIso G w).hom = (sheafIso F v).hom ≫ solutionMap f.property := by
  simp only [cohomology,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end SharpPeriods.PerverseMorphisms
