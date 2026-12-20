module

public import PeriodAnalyticDR.Exterior

@[expose] public section

/-!
# The covariant exterior differential squares to zero
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable {k : ℕ} {x : Points X} {s t : Forms F k}

theorem exterior_smul (c : ℂ) (s : Forms F k) : exterior (c • s) = c • exterior s := by
  funext x a
  rw [exterior, pull_smul, extDeriv_smul]
  rfl

theorem exterior_zero : exterior (0 : Forms F k) = 0 := by
  funext x a
  rw [exterior, pull_zero, extDeriv, fderiv_zero]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Vec a.n) ℂ)

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem LocalForm.diff (h : LocalForm F k x s) (a : TangentProbe F x) :
    DifferentiableAt ℂ (pull a s) a.z := by
  induction h with
  | zero => rw [pull_zero]; exact differentiableAt_const _
  | add _ _ hu hv => rw [pull_add]; exact hu.add hv
  | smul c _ hu => rw [pull_smul]; exact hu.const_smul c
  | congr _ e hu => exact hu.congr_of_eventuallyEq (pull_congr a e).symm
  | term e he => exact e.diff a he.self_of_nhds

theorem exterior_add (hs : LocalForm F k x s) (ht : LocalForm F k x t) :
    exterior (s+t) x = exterior s x + exterior t x := by
  funext a
  rw [exterior, pull_add, extDeriv_add (hs.diff a) (ht.diff a)]
  rfl

theorem exterior_add_near (hs : LocalForm F k x s) (ht : LocalForm F k x t) :
    ∀ᶠ y in 𝓝 x, exterior (s+t) y = (exterior s + exterior t) y :=
  (hs.near.and ht.near).mono fun _ h => exterior_add h.1 h.2

theorem LocalForm.derivative (h : LocalForm F k x s) : LocalForm F (k+1) x (exterior s) := by
  induction h with
  | zero => rw [exterior_zero]; exact .zero
  | add hu hv a b => exact (a.add b).congr ((exterior_add_near hu hv).mono fun _ e => e.symm)
  | smul c _ a => rw [exterior_smul]; exact a.smul c
  | congr _ e a => exact a.congr (exterior_local e)
  | term e h =>
    exact (LocalForm.term e.deriv (h.mono fun _ v => e.deriv_valid v)).congr
      (h.mono fun _ v => (e.exterior_eval v).symm)

/-- Flatness of the connection makes the bundle-valued covariant
exterior derivative square to zero in every degree. -/
theorem LocalForm.square (h : LocalForm F k x s) : exterior (exterior s) x = 0 := by
  induction h with
  | zero => rw [exterior_zero, exterior_zero]; rfl
  | add hu hv a b =>
    rw [exterior_congr (exterior_add_near hu hv), exterior_add hu.derivative hv.derivative, a, b, add_zero]
  | smul c _ a =>
    rw [exterior_smul, exterior_smul, Pi.smul_apply, a]
    funext w
    ext v
    exact mul_zero c
  | congr _ e a => exact (exterior_congr (exterior_local e)).symm.trans a
  | term e h =>
    rw [exterior_congr (h.mono fun _ v => e.exterior_eval v),
      e.deriv.exterior_eval (e.deriv_valid h.self_of_nhds)]
    exact e.twice h.self_of_nhds

end SharpPeriods.AnalyticDR
