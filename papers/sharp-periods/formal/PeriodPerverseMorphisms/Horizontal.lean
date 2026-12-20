module

public import PeriodPerverseMorphisms.Fiber

@[expose] public section

/-!
# Detection of dual horizontal sections by the full solution sheaf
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

variable {O : Set (Schemes.Point S)} {g : DualSection M}

theorem local_solution (h : ∀ x ∈ O, ∀ s ∈ kernel F x, ∀ᶠ y in 𝓝 x, s y (g y) = s x (g x))
    (x : Schemes.Point S) (hx : x ∈ O) :
    ∃ (U : Set (Schemes.Point S)) (v : DualSection M), x ∈ U ∧ Horizontal F U v ∧
      ∀ᶠ y in 𝓝 x, g y = v y := by
  obtain ⟨D,hu,_⟩ := solutions F x univ_mem
  let b := (D.basis _ hu).symm (g x)
  refine ⟨D.O,D.family b,hu,D.flat b,?_⟩
  have e (i : Fin D.r) := h x hx _ (constant_mem D hu (LinearMap.proj i))
  filter_upwards [D.opened.mem_nhds hu,eventually_all.mpr e] with y hy he
  rw [← D.eqn _ hy]
  apply (D.basis _ hy).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext i
  have k := he i
  unfold constantSection at k
  rw [dite_eq_left hy,dite_eq_left hu] at k
  exact k

theorem horizontal (h : ∀ x ∈ O, ∀ s ∈ kernel F x, ∀ᶠ y in 𝓝 x, s y (g y) = s x (g x)) :
    Horizontal F O g where
  analytic p x hp hx U hU w := by
    obtain ⟨W,v,hw,hv,e⟩ := local_solution h (p x) hx
    apply (hv.analytic p x hp hw U hU w).congr
    filter_upwards [hp.continuous.eventually e] with y hy
    exact congrArg (fun q : Dual M (p y) => q.eval w) hy.symm
  rule p x hp hx U hU u δ hδ w := by
    obtain ⟨W,v,hw,hv,e⟩ := local_solution h (p x) hx
    have he : (fun y => (g (p y)).eval w) =ᶠ[𝓝 x] (fun y => (v (p y)).eval w) := by
      filter_upwards [hp.continuous.eventually e] with y hy
      exact congrArg (fun q : Dual M (p y) => q.eval w) hy
    rw [he.fderiv_eq,e.self_of_nhds]
    exact hv.rule p x hp hw U hU u δ hδ w

end SharpPeriods.PerverseMorphisms
