module

public import PeriodAnalyticComparison.Complex

@[expose] public section

/-!
# Naturality on degree-zero cohomology
-/

namespace SharpPeriods.AnalyticComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison HodgeSheaf AnalyticDR

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
open Opposite TopologicalSpace
variable {S : Schemes.Space} {M N : S.left.Modules} {F : Connection M} {G : Connection N} {f : M ⟶ N}
variable (h : RationalMorphism.Flat G F f) {x : Points S}
variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
open HomologicalComplex

theorem into_cycles {K : CochainComplex (Sheaves S) ℤ} {i : ℤ} (L : Leading F K i) :
    K.homologyπ i ≫ L.homology.hom ≫ L.into = K.iCycles i := by
  have hn : (ComplexShape.up ℤ).next i = i + 1 := ComplexShape.next_eq' _ rfl
  have := K.isIso_homologyπ (i-1) i (ComplexShape.prev_eq' _ (sub_add_cancel _ _)) L.before
  let c := K.cyclesIsKernel i (i+1) hn
  change K.homologyπ i ≫ (inv (K.homologyπ i) ≫ (c.conePointUniqueUpToIso L.limit).hom) ≫ L.into = _
  rw [Category.assoc,IsIso.hom_inv_id_assoc]
  exact c.conePointUniqueUpToIso_hom_comp L.limit WalkingParallelPair.zero

theorem degree_zero :
    homologyMap (chain h) 0 ≫ (AnalyticDR.homology G).hom = (AnalyticDR.homology F).hom ≫ solutionMap h := by
  apply (cancel_epi ((complex F).homologyπ 0)).mp
  apply (cancel_mono (leading G).into).mp
  change ((complex F).homologyπ 0 ≫ homologyMap (chain h) 0 ≫ (leading G).homology.hom) ≫ (leading G).into =
    ((complex F).homologyπ 0 ≫ (leading F).homology.hom ≫ solutionMap h) ≫ (leading G).into
  simp only [Category.assoc]
  rw [homologyπ_naturality_assoc,into_cycles,cyclesMap_i,← leading_square,reassoc_of% (into_cycles (leading F))]

end
end SharpPeriods.AnalyticComparison
