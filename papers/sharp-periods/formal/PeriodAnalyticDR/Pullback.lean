module

public import PeriodAnalyticDR.Analytic
public import PeriodAnalyticDR.Calculus

@[expose] public section

/-!
# Analyticity and differentiation in probe coordinates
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

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem Term.analytic (e : Term F k) (h : e.valid x) (a : TangentProbe F x) :
    AnalyticAt ℂ (pull a e.eval) a.z := by
  have hu := h.2.2 a
  have hw : AnalyticAt ℂ e.w ((e.u ∘ a.p) a.z) := by
    rw [Function.comp_apply, a.center]
    exact h.2.1
  have g : AnalyticAt ℂ (e.inCoords a) a.z := analytic_comp (hw.comp hu) hu.fderiv
  exact (analyticAt_const.smul g).congr (e.pull_eval a h).symm

theorem LocalForm.analytic (h : LocalForm F k x s) (a : TangentProbe F x) :
    AnalyticAt ℂ (pull a s) a.z := by
  induction h with
  | zero => rw [pull_zero]; exact analyticAt_const
  | add _ _ u v => rw [pull_add]; exact u.add v
  | smul c _ u => rw [pull_smul]; exact analyticAt_const.smul u
  | congr _ e u => exact u.congr (pull_congr a e)
  | term e h => exact e.analytic h.self_of_nhds a

theorem pull_exterior (a : TangentProbe F x) (s : Forms F k) :
    pull a (exterior s) =ᶠ[𝓝 a.z] extDeriv (pull a s) := by
  filter_upwards [valid_near a] with z hz
  rw [pull, dite_eq_left hz]
  rfl

theorem pull_closed (a : TangentProbe F x) (h : ∀ᶠ y in 𝓝 x, exterior s y = 0) :
    extDeriv (pull a s) =ᶠ[𝓝 a.z] 0 :=
  (pull_exterior a s).symm.trans ((pull_congr a h).trans (.of_forall (congrFun (pull_zero a))))

end SharpPeriods.AnalyticDR
