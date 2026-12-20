module

public import PeriodPerverseMorphisms.Dual

@[expose] public section

/-!
# The functor of horizontal sheaves is full on geometric bundles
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

abbrev Flat (F : Connection M) (G : Connection N) := {f : M ⟶ N // RationalMorphism.Flat G F f}

theorem on_fiber (h : RationalMorphism.Flat G F f) (x : Schemes.Point S) :
    primal (solutionMap h) x = Map.fiber f x := by
  refine LinearMap.ext fun a => ?_
  let A := HodgeSheaf.solutions_system F
  obtain ⟨w,hw,he⟩ := A.onto x a
  obtain ⟨U,hu,v,hv⟩ := A.extend hw
  rw [← hv.self_of_nhds.trans he]
  exact image A (HodgeSheaf.solutions_system G) (solutionMap h) v hu

theorem lift_solutions (m : DefinableFrames F) (n : DefinableFrames G) (e : Sol F ⟶ Sol G) :
    ∃ f : Flat F G, solutionMap f.property = e := by
  obtain ⟨f,he⟩ := (RationalMorphism.fully_faithful n m).2 ⟨dual e,preserves e⟩
  have hr : RationalMorphism.Realizes (Map.dual f.val) f.val := fun U a x _ y => (Map.eval f.val x a y).symm
  have eq : Map.dual f.val = dual e := hr.dual.symm.trans (congrArg Subtype.val he)
  refine ⟨f,detected (HodgeSheaf.solutions_system F) (HodgeSheaf.solutions_system G) _ ?_⟩
  funext x
  change primal (solutionMap f.property) x = primal e x
  rw [on_fiber]
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  change a (Map.dual f.val x b) = primal e x a b
  rw [eq,transposed]

theorem fully_faithful (m : DefinableFrames F) (n : DefinableFrames G) :
    Bijective (fun f : Flat F G => solutionMap f.property) :=
  ⟨fun f g e => Subtype.ext (PerversePeriods.solution_faithful f.property g.property e),lift_solutions m n⟩

end SharpPeriods.PerverseMorphisms
