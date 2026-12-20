module

public import PeriodHodgeSheaf.Concentrated

@[expose] public section

/-!
# The derived comparison recovers the original sheaf map
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

open AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M)

variable (K : CochainComplex (Sheaves X) ℤ) (i : ℤ)

open HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

variable {B C : Sheaves X}

abbrev derivedSheaf (i : ℤ) : Sheaves X ⥤ DerivedCategory (Sheaves X) :=
  single _ (ComplexShape.up ℤ) i ⋙ DerivedCategory.Q

theorem inDegree_comp (a : B ≅ C) (e : Realization K i C) :
    inDegree K i ((derivedSheaf i).mapIso a ≪≫ e) = a ≪≫ inDegree K i e := by
  let S := single (Sheaves X) (ComplexShape.up ℤ) i
  let H := DerivedCategory.homologyFunctor (Sheaves X) i
  let T := DerivedCategory.homologyFunctorFactors (Sheaves X) i
  have t : T.inv.app (S.obj B) ≫ H.map (DerivedCategory.Q.map (S.map a.hom)) =
      homologyMap (S.map a.hom) i ≫ T.inv.app (S.obj C) :=
    (T.inv.naturality (S.map a.hom)).symm
  apply Iso.ext
  change (singleObjHomologySelfIso _ i B).inv ≫ T.inv.app (S.obj B) ≫
      H.map (DerivedCategory.Q.map (S.map a.hom) ≫ e.hom) ≫ T.hom.app K =
    a.hom ≫ (singleObjHomologySelfIso _ i C).inv ≫ T.inv.app (S.obj C) ≫
      H.map e.hom ≫ T.hom.app K
  have u := singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) i a.hom
  rw [Functor.map_comp]
  erw [Category.assoc (H.map (DerivedCategory.Q.map (S.map a.hom))),
    reassoc_of% t, Category.assoc (homologyMap (S.map a.hom) i), reassoc_of% u]

theorem inDegree_fromCycles [IsIso (K.homologyπ i)] [QuasiIso (fromCycles K i)] :
    inDegree K i (asIso (DerivedCategory.Q.map (fromCycles K i))) = asIso (K.homologyπ i) := by
  let A := K.cycles i
  let T := DerivedCategory.homologyFunctorFactors (Sheaves X) i
  let H := DerivedCategory.homologyFunctor (Sheaves X) i
  apply Iso.ext
  change (singleObjHomologySelfIso _ i A).inv ≫ T.inv.app (placed i A) ≫
    H.map (DerivedCategory.Q.map (fromCycles K i)) ≫ T.hom.app K = K.homologyπ i
  have t : H.map (DerivedCategory.Q.map (fromCycles K i)) ≫ T.hom.app K =
      T.hom.app (placed i A) ≫ homologyMap (fromCycles K i) i :=
    T.hom.naturality (fromCycles K i)
  erw [t, Iso.inv_hom_id_app_assoc, ← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
    homologyπ_naturality, fromCycles_map, Iso.inv_hom_id_assoc]

theorem inDegree_concentrated [IsIso (K.homologyπ i)] (h : ∀ j ≠ i, K.ExactAt j) :
    inDegree K i (concentrated K i h) = Iso.refl _ := by
  have := fromCycles_quasi K i h
  change inDegree K i ((derivedSheaf i).mapIso (asIso (K.homologyπ i)).symm ≪≫
      asIso (DerivedCategory.Q.map (fromCycles K i))) = _
  rw [inDegree_comp, inDegree_fromCycles]
  simp

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

variable {F K i}

/-- The map lifted into the derived category returns unchanged
under the ordinary cohomology functor. -/
theorem Leading.solutionsIso_realize (L : Leading F K i) (h : ∀ j ≠ i, K.ExactAt j)
    {B : Sheaves X} (e : B ≅ (solutions F).sheaf) :
    L.solutionsIso (L.realize h e) = e := by
  have := K.isIso_homologyπ (i-1) i (ComplexShape.prev_eq' _ (sub_add_cancel _ _)) L.before
  change inDegree K i ((derivedSheaf i).mapIso (e ≪≫ L.homology.symm) ≪≫
    concentrated K i h) ≪≫ L.homology = e
  rw [inDegree_comp, inDegree_concentrated]
  apply Iso.ext
  simp

end SharpPeriods.HodgeSheaf
