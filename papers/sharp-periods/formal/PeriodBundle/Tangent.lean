module

public import PeriodBundle.Connection

@[expose] public section

/-!
# Tangency to any smooth locally embedded base
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Holomorphic logarithmic tangent fields
-/

section Fields

open SharpLN.LN Boxes Exponential AlgebraicChart Horizontal Matrix MvPolynomial

variable {n a r : ℕ} {A : Affine n a}

theorem analytic_det {x : Space n} {B : Space n → Mat r}
    (h : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) : AnalyticAt ℂ (fun y => (B y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h (σ i) i)

theorem analytic_inverse {x : Space n} {B : Space n → Mat r}
    (h : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) (hb : IsUnit (B x)) (i j : Fin r) :
    AnalyticAt ℂ (fun y => (B y)⁻¹ i j) x := by
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hb).ne_zero
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  refine ((analytic_det h).inv hn).mul (analytic_det (fun a b => ?_))
  by_cases e : a = j
  · simp only [e,Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne e]; exact h a b

theorem analytic_field (i : Fin n) {x : Space (n+a)} (hx : x ∈ A.domain) :
    AnalyticAt ℂ (A.field i) x := by
  have h (p q) : AnalyticAt ℂ (fun y => matrix A.eqs y p q) x := eval_analytic _ _
  have ha := analytic_inverse h (A.nonsingular _ hx)
  refine AnalyticAt.pi fun j => ?_
  simp only [Affine.field,Affine.tangent,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct]
  exact (eval_analytic _ _).mul (Finset.analyticAt_fun_sum _ fun t _ => (ha j t).mul analyticAt_const)

theorem analytic_delta (i : Fin n) {x : Space (n+a)} (hx : x ∈ A.domain) {f : Space (n+a) → ℂ}
    (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (A.logDeriv i f) x := by
  unfold Affine.logDeriv
  simp only [Horizontal.differential]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    ((proj_analytic j _).comp (analytic_field i hx)).mul (direction_analytic hf j)

theorem scale_nonzero (D : A.Disc) (i : Fin n) {z : Space n} (hz : z ∈ regularDisc n D.s 32) : scale D i z ≠ 0 := by
  rw [scale_eq D hz.1,Affine.Disc.factor]
  split
  · exact one_ne_zero
  · exact div_ne_zero D.scale_ne ((D.into_good hz).2 i)

end Fields

/-!
## Commutation of the logarithmic coordinate fields on the open stratum
-/

section Swap

open SharpLN.LN Boxes Exponential AlgebraicChart Horizontal Matrix MvPolynomial

variable {n a : ℕ} {A : Affine n a} {f : Space (n+a) → ℂ}

theorem ordinary_rule (D : A.Disc) {z : Space n} (hz : z ∈ polydisc n 32) {i : Fin n}
    (hi : A.u D.center i ≠ 0) (hf : DifferentiableAt ℂ f (D.lift z)) :
    direction (D.order i) (fun w => f (D.lift w)) z = scale D i z * A.logDeriv i f (D.lift z) := by
  have hm := D.mixed_log hz hf i
  have hh : DifferentiableAt ℂ (fun w => f (D.lift w)) z := hf.comp z (D.selector.analytic _ hz).differentiableAt
  simpa only [mixed_direction hh,multiplier,ite_eq_right (mt (D.first i).mp hi),one_mul,scale_eq D hz] using hm

theorem double_rule (D : A.Disc) {z : Space n} (hz : z ∈ polydisc n 32)
    (hc : D.center ∈ A.good) {i j : Fin n} (he : i ≠ j) (hf : AnalyticAt ℂ f (D.lift z)) :
    direction (D.order i) (direction (D.order j) (fun w => f (D.lift w))) z =
      (scale D j z * scale D i z) * A.logDeriv i (A.logDeriv j f) (D.lift z) := by
  have ha := (D.selector.analytic _ hz)
  have ht : direction (D.order j) (fun w => f (D.lift w)) =ᶠ[𝓝 z]
      (fun w => scale D j w * A.logDeriv j f (D.lift w)) := by
    filter_upwards [Cover.disc_open.mem_nhds hz,ha.continuousAt.eventually hf.eventually_analyticAt] with w hw hh
    exact ordinary_rule D hw (hc.2 j) hh.differentiableAt
  rw [direction_congr ht]
  have hq := (analytic_delta j (D.into hz).1 hf).differentiableAt
  have hu : DifferentiableAt ℂ (fun w => scale D j w * A.logDeriv j f (D.lift w)) z :=
    (scale_analytic D hz j).differentiableAt.mul (hq.comp z ha.differentiableAt)
  simpa only [mixed_direction hu,multiplier,ite_eq_right (mt (D.first i).mp (hc.2 i)),one_mul]
    using scale_rule D hz he hq

theorem log_swap (i j : Fin n) {x : Space (n+a)} (hx : x ∈ A.good) (hf : AnalyticAt ℂ f x) :
    A.logDeriv i (A.logDeriv j f) x = A.logDeriv j (A.logDeriv i f) x := by
  by_cases he : i = j
  · subst j; rfl
  obtain ⟨D,hd⟩ := A.disc_exists hx.1
  have hc : D.center ∈ A.good := hd.symm ▸ hx
  obtain ⟨z,hz,hu⟩ := D.represents hx (hd ▸ D.center_inner)
  have hZ := Affine.Model.to_large D (by norm_num) hz
  rw [← hu] at hf ⊢
  have ha : AnalyticAt ℂ (fun w => f (D.lift w)) z := hf.comp (D.selector.analytic _ hZ.1)
  have hv := direction_swap ha (D.order i) (D.order j)
  rw [double_rule D hZ.1 hc he hf,double_rule D hZ.1 hc (Ne.symm he) hf,
    mul_comm (scale D i z) (scale D j z)] at hv
  exact mul_left_cancel₀ (mul_ne_zero (scale_nonzero D j hZ) (scale_nonzero D i hZ)) hv

end Swap

/-!
## Tangency to any smooth locally embedded base
-/

section Tan

open SharpLN.LN Boxes Exponential AlgebraicChart Horizontal Matrix MvPolynomial

variable {n a j : ℕ} {A : Affine n a}

/-- Vectors annihilated by the differentials of all local defining
equations. This works on a locally closed base in positive codimension. -/
def Tangent (U : Set (Space j)) (x v : Space j) :=
  ∀ f : Space j → ℂ, DifferentiableAt ℂ f x → (∀ᶠ y in 𝓝[U] x, f y = 0) → fderiv ℂ f x v = 0

theorem vanishes {x : Space (n+a)} (hx : x ∈ A.good) {f : Space (n+a) → ℂ}
    (hf : DifferentiableAt ℂ f x) (he : ∀ᶠ y in 𝓝[A.good] x, f y = 0) (i : Fin n) :
    A.logDeriv i f x = 0 := by
  obtain ⟨D,hd⟩ := A.disc_exists hx.1
  obtain ⟨z,hz,hu⟩ := D.represents hx (hd ▸ D.center_inner)
  have hZ := Affine.Model.to_large D (by norm_num) hz
  have hi : A.u D.center i ≠ 0 := hd.symm ▸ hx.2 i
  rw [← hu] at hf he ⊢
  have ht : Tendsto D.lift (𝓝 z) (𝓝[A.good] (D.lift z)) := tendsto_nhdsWithin_iff.mpr
    ⟨(D.selector.analytic _ hZ.1).continuousAt,((Cover.disc_open.inter Cover.regular_open).eventually_mem hZ).mono
      fun _ h => D.into_good h⟩
  have h₀ : (fun w => f (D.lift w)) =ᶠ[𝓝 z] (fun _ => 0) := ht.eventually he
  have hu := ordinary_rule D hZ.1 hi hf
  rw [direction_congr h₀] at hu
  have hh : scale D i z * A.logDeriv i f (D.lift z) = 0 := hu.symm.trans (by simp [direction])
  exact (mul_eq_zero.mp hh).resolve_left (scale_nonzero D i hZ)

def velocity (A : Affine n a) (φ : Space (n+a) → Space j) (i : Fin n) (x : Space (n+a)) :=
  fderiv ℂ φ x (A.field i x)

theorem velocity_at {φ : Space (n+a) → Space j} {x : Space (n+a)} (hφ : DifferentiableAt ℂ φ x)
    (i : Fin n) (k : Fin j) : velocity A φ i x k = A.logDeriv i (fun y => φ y k) x :=
  (DFunLike.congr_fun (fderiv_apply hφ k) (A.field i x)).symm

theorem velocity_tangent {φ : Space (n+a) → Space j} {U : Set (Space j)} {x : Space (n+a)} (hx : x ∈ A.good)
    (hφ : DifferentiableAt ℂ φ x) (hm : MapsTo φ A.good U) (i : Fin n) : Tangent U (φ x) (velocity A φ i x) := by
  intro f hf he
  have ht : Tendsto φ (𝓝[A.good] x) (𝓝[U] (φ x)) := hφ.continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
  have hv := vanishes hx (hf.comp x hφ) (ht.eventually he) i
  rwa [Affine.logDeriv,fderiv_comp x hf hφ,ContinuousLinearMap.comp_apply] at hv

end Tan

end
end SharpPeriods.Bundle
