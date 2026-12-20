module

public import PeriodHodgeSheaf.Derived

@[expose] public section

/-!
# The inclusion of leading cycles in the derived category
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

def fromCycles : placed i (K.cycles i) ⟶ K :=
  mkHomFromSingle (K.iCycles i) (fun j _ => K.iCycles_d i j)

theorem fromCycles_map : cyclesMap (fromCycles K i) i =
    (singleObjCyclesSelfIso (ComplexShape.up ℤ) i (K.cycles i)).hom := by
  apply (cancel_mono (K.iCycles i)).mp
  rw [cyclesMap_i, fromCycles, mkHomFromSingle_f, singleObjCyclesSelfIso_hom, Category.assoc]

theorem fromCycles_quasi [IsIso (K.homologyπ i)] (h : ∀ j ≠ i, K.ExactAt j) :
    QuasiIso (fromCycles K i) := by
  refine ⟨fun j => ?_⟩
  by_cases e : j = i
  · subst j
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    have w := homologyπ_naturality (fromCycles K i) i
    rw [fromCycles_map] at w
    have := (placed i (K.cycles i)).isIso_homologyπ _ i rfl rfl
    exact IsIso.of_isIso_fac_left w
  · exact (quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ e)).mpr (h j e)

attribute [local instance] HasDerivedCategory.standard

/-- Passing to the derived category makes the inclusion of
cycles invertible when the other degrees are exact. -/
def concentrated [IsIso (K.homologyπ i)] (h : ∀ j ≠ i, K.ExactAt j) :
    Realization K i (K.homology i) := by
  have := fromCycles_quasi K i h
  let P := single (Sheaves X) (ComplexShape.up ℤ) i
  exact DerivedCategory.Q.mapIso (P.mapIso (asIso (K.homologyπ i)).symm) ≪≫
    asIso (DerivedCategory.Q.map (fromCycles K i))

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

variable {F K i}

def Leading.realize (L : Leading F K i) (h : ∀ j ≠ i, K.ExactAt j)
    {B : Sheaves X} (e : B ≅ (solutions F).sheaf) : Realization K i B := by
  have := K.isIso_homologyπ (i-1) i (ComplexShape.prev_eq' _ (sub_add_cancel _ _)) L.before
  let P := single (Sheaves X) (ComplexShape.up ℤ) i
  exact DerivedCategory.Q.mapIso (P.mapIso (e ≪≫ L.homology.symm)) ≪≫ concentrated K i h

end SharpPeriods.HodgeSheaf
