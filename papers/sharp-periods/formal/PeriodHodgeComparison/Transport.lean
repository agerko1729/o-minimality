module

public import PeriodHodgeComparison.Pairing

@[expose] public section

/-!
# Comparison of flat Betti cycles with horizontal duals
-/

noncomputable section

open Set Filter Matrix SharpPeriods.Exponential AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.HodgeComparison

open AlgebraicBundle
open scoped Schemes
open Hodge (Vec Germs)

variable {X : Schemes.Space} {M : X.left.Modules}

variable {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {F : Connection M} {A : Germs V}

/-- Parallel transport in the dual of the Betti local system.
Testing on the local sections avoids a choice of moving basis. -/
def Carries {Z : Type*} [TopologicalSpace Z] (A : Germs V) (p : Z → Schemes.Point X)
    (w : ∀ t, Module.Dual ℂ (V (p t))) : Prop :=
  ∀ t s, s ∈ A (p t) → ∀ᶠ y in 𝓝 t, w y (s (p y)) = w t (s (p t))

namespace Comparison

variable (C : Comparison A F)
variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

variable {Z : Type} [TopologicalSpace Z] {p : Z → Schemes.Point X}
  {w : ∀ t, Module.Dual ℂ (V (p t))}

private theorem backward (s : Field M) (x : Schemes.Point X) (v : Module.Dual ℂ (V x)) :
    v (C.mapBack s x) = s x (C.cycles x v) := by
  rw [← C.pair x _ v, mapBack, LinearEquiv.apply_symm_apply]

/-- The comparison identifies parallel transport in both directions,
including for paths whose scalar continuation has trivial monodromy
even though their cycle does not. -/
theorem along_iff (hp : Continuous p) :
    Along F p (fun t => C.cycles (p t) (w t)) ↔ Carries A p w := by
  constructor
  · intro h t s hs
    obtain ⟨O, ho, hx, g, hg, he⟩ := h t
    have k := (C.flat _ _).mp hs O (ho.mem_nhds hx) g hg
    filter_upwards [hp.continuousAt.eventually k, he] with y hy hy'
    have ht : C.cycles (p t) (w t) = g (p t) := he.self_of_nhds
    rw [← C.pair, ← C.pair, ht, hy']
    exact hy
  · intro h t
    obtain ⟨D, hx, _⟩ := solutions F (p t) Filter.univ_mem
    let b := (D.basis _ hx).symm (C.cycles _ (w t))
    refine ⟨D.O, D.opened, hx, D.family b, D.flat b, ?_⟩
    let u := fun i : Fin D.r => constantSection D (LinearMap.proj i)
    have k (i : Fin D.r) := h t (C.mapBack (u i)) (C.mapBack_mem (constant_mem D hx _))
    filter_upwards [hp.continuousAt.eventually (D.opened.mem_nhds hx), eventually_all.mpr k] with y hy e
    change p y ∈ D.O at hy
    rw [← D.eqn _ hy]
    apply (D.basis _ hy).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext i
    have ki := e i
    rw [C.backward, C.backward] at ki
    dsimp only [u, constantSection] at ki
    rw [dite_eq_left hy, dite_eq_left hx] at ki
    exact ki

end Comparison

end SharpPeriods.HodgeComparison
