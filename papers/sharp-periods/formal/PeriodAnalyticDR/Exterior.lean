module

public import PeriodAnalyticDR.Terms

@[expose] public section

/-!
# Differentiating a holomorphic form in a horizontal frame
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

def exterior (s : Forms F k) : Forms F (k+1) :=
  fun _ a => extDeriv (pull a s) a.z

theorem exterior_congr (e : ∀ᶠ y in 𝓝 x, s y = t y) : exterior s x = exterior t x :=
  funext fun a => (pull_congr a e).extDeriv_eq

theorem exterior_local (e : ∀ᶠ y in 𝓝 x, s y = t y) :
    ∀ᶠ y in 𝓝 x, exterior s y = exterior t y :=
  (eventually_eventually_nhds.mpr e).mono fun _ h => exterior_congr h

namespace Term

variable (e : Term F k) (a : TangentProbe F x)

def deriv : Term F (k+1) := ⟨e.m, e.u, e.b, extDeriv e.w⟩

theorem deriv_valid (he : e.valid x) : e.deriv.valid x := by
  refine ⟨he.1, ?_, he.2.2⟩
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Vec e.m) ℂ).analyticAt _).comp
    he.2.1.fderiv

def inCoords (z : Vec a.n) :=
  (e.w ((e.u ∘ a.p) z)).compContinuousLinearMap (fderiv ℂ (e.u ∘ a.p) z)

theorem eval_eq : e.eval x a = e.b x (a.g x) • e.inCoords a a.z := by
  unfold eval inCoords
  rw [Function.comp_apply, a.center]

theorem twice (he : e.valid x) : e.deriv.deriv.eval x = 0 := by
  funext a
  have h := extDeriv_extDeriv_apply (he.2.1.contDiffAt (n := ⊤)) le_top
  change e.b x (a.g x) • (extDeriv (extDeriv e.w) (e.u x)).compContinuousLinearMap _ = 0
  rw [h]
  ext v
  exact mul_zero _

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem pull_eval (he : e.valid x) :
    pull a e.eval =ᶠ[𝓝 a.z] e.b x (a.g x) • e.inCoords a := by
  have h := (approaches a).eventually (he.1 _ a.neighborhood a.g a.flat)
  filter_upwards [valid_near a, h] with z hz eb
  rw [pull, dite_eq_left hz]
  exact congrArg (fun c : ℂ => c • e.inCoords a z) eb

theorem diff (he : e.valid x) : DifferentiableAt ℂ (pull a e.eval) a.z := by
  have hu := he.2.2 a
  have hw : AnalyticAt ℂ e.w ((e.u ∘ a.p) a.z) := by rw [Function.comp_apply, a.center]; exact he.2.1
  have h : DifferentiableAt ℂ (e.inCoords a) a.z :=
    (hw.comp hu).differentiableAt.continuousAlternatingMapCompContinuousLinearMap hu.fderiv.differentiableAt
  exact (h.const_smul _).congr_of_eventuallyEq (e.pull_eval a he)

/-- Both coordinate and frame changes are absorbed by pullback of
the exterior derivative and local constancy of the contraction. -/
theorem exterior_eval (he : e.valid x) : exterior e.eval x = e.deriv.eval x := by
  funext a
  have hu := he.2.2 a
  have hw : DifferentiableAt ℂ e.w ((e.u ∘ a.p) a.z) := by
    rw [Function.comp_apply, a.center]
    exact he.2.1.differentiableAt
  rw [exterior, (e.pull_eval a he).extDeriv_eq, extDeriv_smul, e.deriv.eval_eq]
  exact congrArg (fun v : Form a.n (k+1) => e.b x (a.g x) • v)
    (extDeriv_pullback hw (hu.contDiffAt (n := ⊤)) le_top)

end Term

end SharpPeriods.AnalyticDR
