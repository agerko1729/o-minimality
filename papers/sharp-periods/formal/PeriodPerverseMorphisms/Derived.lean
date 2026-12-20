module

public import PeriodPerverseMorphisms.Solutions

@[expose] public section

/-!
# Full faithfulness in the derived category on the smooth stratum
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

abbrev DR (F : Connection M) := Q.obj (complex F)
abbrev H₀ (S : Schemes.Space) := homologyFunctor (HodgeSheaf.Sheaves S) 0

def asSingle (F : Connection M) := unshift F (realize F 0 (Iso.refl (Sol F)))

def asSol (F : Connection M) : (H₀ S).obj (DR F) ≅ Sol F :=
  (homologyFunctorFactors _ 0).app (complex F) ≪≫ homology F

def onSol (e : DR F ⟶ DR G) : Sol F ⟶ Sol G := (asSol F).inv ≫ (H₀ S).map e ≫ (asSol G).hom

theorem onSol_inj : Injective (onSol (F := F) (G := G)) := by
  intro e f h
  have t : (H₀ S).map e = (H₀ S).map f :=
    (cancel_mono (asSol G).hom).mp ((cancel_epi (asSol F).inv).mp h)
  apply (cancel_epi (asSingle F).hom).mp
  apply AnalyticComparison.faithful (asSingle G)
  rw [Functor.map_comp,Functor.map_comp,t]

def deRham (f : Flat F G) : DR F ⟶ DR G := Q.map (chain f.property)

theorem onSol_eq (f : Flat F G) : onSol (deRham f) = solutionMap f.property := by
  let E := homologyFunctorFactors (HodgeSheaf.Sheaves S) 0
  have e : (H₀ S).map (deRham f) ≫ E.hom.app (complex G) =
      E.hom.app (complex F) ≫ HomologicalComplex.homologyMap (chain f.property) 0 := E.hom.naturality _
  unfold onSol
  rw [Iso.inv_comp_eq]
  change (H₀ S).map (deRham f) ≫ E.hom.app _ ≫ (homology G).hom =
    (E.hom.app _ ≫ (homology F).hom) ≫ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (homology G).hom) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (E.hom.app (complex F) ≫ ·) (degree_zero f.property)).trans
      (Category.assoc _ _ _).symm)))

theorem derived (m : DefinableFrames F) (n : DefinableFrames G) :
    Bijective (deRham (F := F) (G := G)) := by
  refine ⟨fun f g e => Subtype.ext (PerversePeriods.derived_faithful f.property g.property e),fun t => ?_⟩
  obtain ⟨f,hf⟩ := lift_solutions m n (onSol t)
  exact ⟨f,onSol_inj ((onSol_eq f).trans hf)⟩

end SharpPeriods.PerverseMorphisms
