module

public import PeriodCriterion.Tubes
public import PeriodCriterion.Tensors
public import SharpLN.RetractionRows

@[expose] public section

/-!
# Rational rows for the graph equations with arbitrary denominators
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation SmoothSA Filter Set

open scoped ContDiff Topology
variable {n k : ℕ}

namespace Entry
variable (A : Entry n k)

def row (i : Fin k) (z : RealSpace (n+k)) : RealSpace (n+k) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (right n k i) -
    ∑ j, (A.num i j z / A.den z) • ContinuousLinearMap.proj (left n k j)

def test (i : Fin k) (z v : RealSpace (n+k)) :=
  A.den z * v (right n k i) - ∑ j, A.num i j z * v (left n k j)

theorem row_eq {z : RealSpace (n+k)} (hz : A.den z ≠ 0) (i : Fin k) (v : RealSpace (n+k)) :
    A.den z * A.row i z v = A.test i z v := by
  simp only [row,test,sub_apply,sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by field_simp)

theorem row_smooth {z : RealSpace (n+k)} (hz : A.den z ≠ 0) (i : Fin k) :
    ContDiffAt ℝ 1 (A.row i) z := by
  refine contDiffAt_const.sub (ContDiffAt.sum (fun j _ => ?_))
  exact ((polynomial_smooth (A.num_cost i j)).contDiffAt.div
    (polynomial_smooth A.den_cost).contDiffAt hz).smul contDiffAt_const

theorem defect_left (z : RealSpace (n+k)) (i : Fin n) : A.defect z (Fin.castAdd k i) = 0 := by
  change z (left n k i) - A.param.map (project (left n k) z) (left n k i) = 0
  exact sub_eq_zero.mpr (congrFun (A.param.recover (project (left n k) z)) i).symm

theorem defect_right (z : RealSpace (n+k)) (i : Fin k) :
    A.defect z (Fin.natAdd n i) = z (right n k i) - A.val (project (left n k) z) i := by
  unfold defect reset param Param.value
  simp only [Pi.sub_apply,Function.comp_apply,Presentation.join,Fin.append_right]
  rfl

theorem defect_smooth {z : RealSpace (n+k)} (hz : z ∈ A.tube) :
    ContDiffAt ℝ 1 A.defect z :=
  contDiffAt_id.sub (((A.dynamics.smooth _ ((A.tube_iff z).mp hz).1).of_le (by simp)).comp z
    (linearProject (left n k)).contDiff.contDiffAt)

theorem row_deriv {z : RealSpace (n+k)} (hz : z ∈ A.tube) (i : Fin k) :
    fderiv ℝ (fun y => A.defect y (Fin.natAdd n i)) z = A.row i (A.reset z) := by
  let x := project (left n k) z
  have hx : x ∈ A.param.box := ((A.tube_iff z).mp hz).1
  have h := (contDiffAt_pi.mp (A.smooth x hx) i).differentiableAt (by simp)
  let f : RealSpace (n+k) →L[ℝ] ℝ := ContinuousLinearMap.proj (right n k i)
  have hd := f.hasFDerivAt.sub (h.hasFDerivAt.comp z (linearProject (left n k)).hasFDerivAt)
  change HasFDerivAt (fun y => y (right n k i) - A.val (project (left n k) y) i) _ z at hd
  simp only [defect_right,hd.fderiv]
  ext v
  have hn : A.den (A.reset z) ≠ 0 := A.nonzero x hx
  apply mul_left_cancel₀ hn
  rw [A.row_eq hn]
  change A.den (A.reset z) * (v (right n k i) - fderiv ℝ (fun y => A.val y i) x
    (project (left n k) v)) = _
  rw [mul_sub,mul_comm (A.den _) (fderiv _ _ _ _)]
  exact congrArg _ (A.equation x hx i (project (left n k) v))

end Entry

end SharpPeriods.Criterion
