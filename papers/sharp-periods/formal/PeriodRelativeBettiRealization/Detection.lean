module

public import PeriodAnalyticComparison.Derived

@[expose] public section

/-!
# The derived analytic complex detects flat algebraic maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [Smooth S.hom]

open AnalyticComparison HodgeBundles HodgeComparison

variable {M N : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  {F : Connection M} {G : Connection N} {f g : M ⟶ N}
  (h : RationalMorphism.Flat G F f) (k : RationalMorphism.Flat G F g)

/-- Local horizontal sections pass through every vector. On a smooth
algebraic scheme, the induced maps on all complex fibers determine
the original sheaf morphism. -/
theorem solution_faithful (e : solutionMap h = solutionMap k) : f = g := by
  have hp (x : Schemes.Point S) (v : Fibre M x) : Map.fiber f x v = Map.fiber g x v := by
    have H := HodgeSheaf.solutions_system F
    obtain ⟨a,ha,hv⟩ := H.onto x v
    obtain ⟨U,hu,u,he⟩ := H.extend ha
    have hw : u.val x = v := he.self_of_nhds.trans hv
    rw [← hw]
    exact congrArg (fun t : (HodgeSheaf.solutions F).sheaf ⟶ (HodgeSheaf.solutions G).sheaf =>
      ((t.hom.app (Opposite.op U)).hom u : (HodgeSheaf.solutions G).sections U).val x) e
  have hf : RationalMorphism.Realizes (Map.dual f) f :=
    fun U a x _ y => (Map.eval f x a y).symm
  apply hf.unique
  intro U a x _ y
  have hw := LinearMap.congr_fun (hp x (sectionValue a x)).symm y
  rw [Map.section_fiber] at hw
  exact hw

/-- Faithfulness on flat maps into the unbounded derived category.
Degree zero suffices to detect equality. -/
theorem derived_faithful (e : DerivedCategory.Q.map (chain h) = DerivedCategory.Q.map (chain k)) :
    f = g := by
  apply solution_faithful h k
  apply (cancel_epi (AnalyticDR.homology F).hom).mp
  rw [← degree_zero,← degree_zero]
  let T := DerivedCategory.homologyFunctorFactors (HodgeSheaf.Sheaves S) 0
  have hz : HomologicalComplex.homologyMap (chain h) 0 = HomologicalComplex.homologyMap (chain k) 0 := by
    apply (cancel_epi (T.hom.app (AnalyticDR.complex F))).mp
    have he := congrArg (DerivedCategory.homologyFunctor (HodgeSheaf.Sheaves S) 0).map e
    exact (T.hom.naturality _).symm.trans ((congrArg (· ≫ T.hom.app _) he).trans (T.hom.naturality _))
  rw [hz]

end SharpPeriods.PerversePeriods
