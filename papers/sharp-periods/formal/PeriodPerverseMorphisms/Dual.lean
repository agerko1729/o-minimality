module

public import PeriodPerverseMorphisms.Horizontal

@[expose] public section

/-!
# Dualizing a morphism of horizontal sheaves gives a horizontal family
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

abbrev Sol (F : Connection M) := (HodgeSheaf.solutions F).sheaf
variable (e : Sol F ⟶ Sol G)

abbrev primal := fiber (HodgeSheaf.solutions_system F) (HodgeSheaf.solutions_system G) e

def bidual (F : Connection M) (x : Schemes.Point S) : Dual M x ≃ₗ[ℂ] Module.Dual ℂ (Fibre M x) := by
  have : FiniteDimensional ℂ (Dual M x) := by
    obtain ⟨D,hx,_⟩ := solutions F x univ_mem
    exact FiniteDimensional.of_surjective (D.basis _ hx).toLinearMap (D.basis _ hx).surjective
  exact Module.evalEquiv ℂ (Dual M x)

theorem bidual_eq (x : Schemes.Point S) (w : Dual M x) (v : Fibre M x) : bidual F x w v = v w := rfl

def dual : RationalTransport.Family N M := fun x =>
  (bidual F x).symm.toLinearMap.comp ((primal e x).dualMap.comp (bidual G x).toLinearMap)

theorem transposed (x : Schemes.Point S) (a : Fibre M x) (b : Dual N x) :
    a (dual e x b) = primal e x a b := by
  rw [← bidual_eq (F := F)]
  change bidual F x ((bidual F x).symm _) a = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem preserves : RationalTransport.Preserves G F (dual e) := by
  intro O ho g hg
  apply horizontal
  intro x hx s hs
  have h : (fun y => primal e y (s y)) ∈ kernel G x := sends _ _ e hs
  filter_upwards [h O (ho.mem_nhds hx) g hg] with y hy
  exact (transposed e y _ _).trans (hy.trans (transposed e x _ _).symm)

end SharpPeriods.PerverseMorphisms
