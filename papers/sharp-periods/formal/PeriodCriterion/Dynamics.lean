module

public import PeriodCriterion.Products
public import SharpLN.RationalRows

@[expose] public section

/-!
# Joint degree bounds for directional derivatives along the parameter box
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation SmoothSA Set

open scoped ContDiff

variable {n k m l d e : ℕ}

structure Dynamics (P : Param n m) (d : ℕ) where
  smooth : ∀ x ∈ P.box, ContDiffAt ℝ ∞ P.map x
  den : RealSpace m → ℝ
  cost : BExpr d den
  nonzero : ∀ x ∈ P.box, den (P.map x) ≠ 0
  deriv : ∀ (i : Fin m) (w : RealSpace n), ∃ q : RealSpace m → ℝ, BExpr d q ∧
    ∀ x ∈ P.box, fderiv ℝ (fun y => P.map y i) x w * den (P.map x) = q (P.map x)

def Dynamics.mono {P : Param n m} (A : Dynamics P d) (h : d ≤ e) : Dynamics P e where
  smooth := A.smooth
  den := A.den
  cost := A.cost.mono h
  nonzero := A.nonzero
  deriv i w := by
    obtain ⟨p,hp,he⟩ := A.deriv i w
    exact ⟨p,hp.mono h,he⟩

theorem deriv_var (i : Fin n) (x w : RealSpace n) :
    fderiv ℝ (fun y : RealSpace n => y i) x w = w i :=
  congrArg (fun f : RealSpace n →L[ℝ] ℝ => f w)
    ((ContinuousLinearMap.proj i : RealSpace n →L[ℝ] ℝ).hasFDerivAt (x := x)).fderiv

def Dynamics.free (a b : RealSpace n) : Dynamics (.free a b) 0 where
  smooth _ _ := contDiffAt_id
  den _ := 1
  cost := BExpr.const 1
  nonzero _ _ := one_ne_zero
  deriv i w := ⟨fun _ => w i,BExpr.const _,fun x _ => by
    change fderiv ℝ (fun y : RealSpace n => y i) x w * 1 = _
    rw [mul_one,deriv_var]⟩

theorem smooth_join {f : RealSpace n → RealSpace m} {g : RealSpace n → RealSpace l}
    {x : RealSpace n} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => join (f y,g y)) x := by
  apply contDiffAt_pi.mpr
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · simpa only [Presentation.join,Fin.append_left] using contDiffAt_pi.mp hf i
  · simpa only [Presentation.join,Fin.append_right] using contDiffAt_pi.mp hg i

def Entry.dynamics (A : Entry n k) : Dynamics A.param A.degree where
  smooth x hx := smooth_join contDiffAt_id (A.smooth x hx)
  den := A.den
  cost := A.den_cost
  nonzero := A.nonzero
  deriv := by
    refine Fin.addCases (fun i w => ?_) (fun i w => ?_)
    · refine ⟨fun z => w i * A.den z,BExpr.scale _ A.den_cost,fun x _ => ?_⟩
      simp only [Entry.param,Param.value,Presentation.join,Fin.append_left,deriv_var]
    · refine ⟨fun z => ∑ j, w j * A.num i j z,BExpr.sum (fun j => BExpr.scale _ (A.num_cost i j)),
        fun x hx => ?_⟩
      simpa only [Entry.param,Param.value,Presentation.join,Fin.append_right,mul_comm] using A.equation x hx i w

end SharpPeriods.Criterion
