module

public import PeriodCriterion.Dynamics

@[expose] public section

/-!
# Clearing derivatives on independent blocks adds their degrees
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation SmoothSA Set

open scoped ContDiff
variable {n m k l d e : ℕ}

theorem expr_project (u : Fin m ↪ Fin l) {f : RealSpace m → ℝ} (hf : BExpr d f) :
    BExpr d (fun z => f (project u z)) :=
  polynomial_preimage hf (fun i => BExpr.var (u i))

theorem pull_deriv (u : Fin n ↪ Fin k) {f : RealSpace n → ℝ} {x : RealSpace k}
    (hf : DifferentiableAt ℝ f (project u x)) (w : RealSpace k) :
    fderiv ℝ (fun y => f (project u y)) x w = fderiv ℝ f (project u x) (project u w) :=
  congrArg (fun g : RealSpace k →L[ℝ] ℝ => g w)
    (hf.hasFDerivAt.comp x (linearProject u).hasFDerivAt).fderiv

def Dynamics.mul {P : Param n m} {Q : Param k l}
    (A : Dynamics P d) (B : Dynamics Q e) : Dynamics (P.mul Q) (d+e) where
  smooth x hx := by
    rw [Param.mul_box] at hx
    exact smooth_join ((A.smooth _ hx.1).comp x (linearProject (left n k)).contDiff.contDiffAt)
      ((B.smooth _ hx.2).comp x (linearProject (right n k)).contDiff.contDiffAt)
  den z := A.den (project (left m l) z) * B.den (project (right m l) z)
  cost := (expr_project _ A.cost).mul (expr_project _ B.cost)
  nonzero x hx := by
    rw [Param.mul_box] at hx
    simp only [Param.mul,left_join,right_join]
    exact mul_ne_zero (A.nonzero _ hx.1) (B.nonzero _ hx.2)
  deriv := by
    refine Fin.addCases (fun i w => ?_) (fun i w => ?_)
    · obtain ⟨p,hp,he⟩ := A.deriv i (project (left n k) w)
      refine ⟨_,(expr_project (left m l) hp).mul (expr_project (right m l) B.cost),fun x hx => ?_⟩
      rw [Param.mul_box] at hx
      have hd := (contDiffAt_pi.mp (A.smooth _ hx.1) i).differentiableAt (by simp)
      simp only [Param.mul,left_join,right_join]
      simp only [Presentation.join,Fin.append_left]
      rw [pull_deriv (left n k) hd,← mul_assoc,he _ hx.1]
    · obtain ⟨p,hp,he⟩ := B.deriv i (project (right n k) w)
      refine ⟨_,(expr_project (left m l) A.cost).mul (expr_project (right m l) hp),fun x hx => ?_⟩
      rw [Param.mul_box] at hx
      have hd := (contDiffAt_pi.mp (B.smooth _ hx.2) i).differentiableAt (by simp)
      simp only [Param.mul,left_join,right_join]
      simp only [Presentation.join,Fin.append_right]
      rw [pull_deriv (right n k) hd,mul_left_comm,he _ hx.2]

end SharpPeriods.Criterion
