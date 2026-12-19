module

public import PeriodCriterion.Dynamics
public import SharpLN.RealJacobian
public import SharpLN.SmoothTangent

@[expose] public section

/-!
# Degree of a cleared derivative of a polynomial test
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation SmoothSA Set

open scoped ContDiff

variable {n m b d e : ℕ} {P : Param n m}

/-- An ambient polynomial restricted to the product of the graphs. -/
def Trace (P : Param n m) (d : ℕ) (f : RealSpace n → ℝ) :=
  ∃ g, BExpr d g ∧ f = g ∘ P.map

namespace Trace

variable {f g : RealSpace n → ℝ}

theorem mono (hf : Trace P d f) (h : d ≤ e) : Trace P e f := by
  obtain ⟨f',h',rfl⟩ := hf
  exact ⟨_,h'.mono h,rfl⟩

theorem test (p : MvPolynomial (Fin m) ℝ) (h : p.totalDegree ≤ d) :
    Trace P d (fun x => MvPolynomial.eval (P.map x) p) :=
  ⟨_,⟨p,h,fun _ => rfl⟩,rfl⟩

theorem base (p : MvPolynomial (Fin n) ℝ) (h : p.totalDegree ≤ d) :
    Trace P d (fun x => MvPolynomial.eval x p) := by
  refine ⟨fun z => MvPolynomial.eval (project P.base z) p,
    BExpr.subst _ h (fun i => BExpr.var _),?_⟩
  ext x
  simp only [Function.comp_apply,P.recover]

theorem mul (hf : Trace P d f) (hg : Trace P e g) : Trace P (d+e) (fun x => f x * g x) := by
  obtain ⟨_,hu,rfl⟩ := hf
  obtain ⟨_,hv,rfl⟩ := hg
  exact ⟨_,hu.mul hv,rfl⟩

theorem tilt (hf : Trace P d f) (hg : Trace P d g) (t : ℝ) :
    Trace P d (Morse.tilt f g t) := by
  obtain ⟨_,hu,rfl⟩ := hf
  obtain ⟨_,hv,rfl⟩ := hg
  refine ⟨_,BExpr.scale (t^2)⁻¹ (hu.sub (BExpr.scale t hv)),?_⟩
  ext x
  simp only [Morse.tilt,Function.comp_apply,div_eq_mul_inv,mul_comm]

theorem smooth (hf : Trace P d f) (A : Dynamics P b) {x : RealSpace n} (hx : x ∈ P.box) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨_,⟨p,_,he⟩,rfl⟩ := hf
  rw [← funext he]
  exact ((smooth_polynomial p).of_le (by simp)).contDiffAt.comp x (A.smooth x hx)

theorem cleared (hf : Trace P d f) (A : Dynamics P b) (w : RealSpace n) :
    ∃ q, BExpr (d+b) q ∧ ∀ x ∈ P.box, fderiv ℝ f x w * A.den (P.map x) = q (P.map x) := by
  obtain ⟨_,⟨p,hp,he⟩,rfl⟩ := hf
  rw [← funext he]
  choose q hq hq' using fun i => A.deriv i w
  refine ⟨fun z => ∑ i, MvPolynomial.eval z (MvPolynomial.pderiv i p) * q i z,
    BExpr.sum (fun i => (show BExpr d _ from
      ⟨_,(PathPolynomial.partial_degree _ _).trans hp,fun _ => rfl⟩).mul (hq i)),?_⟩
  intro x hx
  have h := (A.smooth x hx).differentiableAt (by simp)
  have he' (i : Fin m) : fderiv ℝ (fun y => P.map y i) x w = fderiv ℝ P.map x w i :=
    congrArg (fun u : RealSpace n →L[ℝ] ℝ => u w)
      (((ContinuousLinearMap.proj i : RealSpace m →L[ℝ] ℝ).hasFDerivAt.comp x h.hasFDerivAt).fderiv)
  rw [((Ordinary.polynomial_deriv p _).comp x h.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,Ordinary.gradient_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,← he',hq' i x hx]

end Trace

end SharpPeriods.Criterion
