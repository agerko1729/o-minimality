module

public import PeriodPureOne
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! # Exterior derivatives and area under complex coordinate changes. -/

noncomputable section

open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureSurface

abbrev Cov := ℂ →L[ℝ] ℝ
def wedge (a b : Cov) : ℝ := a 1 * b I - a I * b 1

theorem expand (a : Cov) (z : ℂ) : a z = z.re * a 1 + z.im * a I := by
  have h : z.re • (1:ℂ) + z.im • I = z := by simp
  conv_lhs => rw [←h,map_add,map_smul,map_smul]
  rfl

theorem det (p : ℂ →L[ℝ] ℂ) : p.det = (p 1).re * (p I).im - (p I).re * (p 1).im := by
  change LinearMap.det p.toLinearMap = _
  rw [←LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI]

theorem change (p : ℂ →L[ℝ] ℂ) (a b : Cov) :
    wedge (a.comp p) (b.comp p) = p.det * wedge a b := by
  unfold wedge
  rw [det]
  simp only [ContinuousLinearMap.comp_apply,expand _ (p 1),expand _ (p I)]
  ring

theorem jacobian {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    (fderiv ℝ f z).det = normSq (deriv f z) := by
  rw [det,h.fderiv_restrictScalars ℝ]
  change (fderiv ℂ f z 1).re * (fderiv ℂ f z I).im -
    (fderiv ℂ f z I).re * (fderiv ℂ f z 1).im = _
  have a : fderiv ℂ f z I = I * deriv f z := by
    rw [←fderiv_apply_one_eq_deriv,←smul_eq_mul,←map_smul]
    simp
  simp [a,normSq_apply]

theorem area {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    wedge (fderiv ℝ (re ∘ f) z) (fderiv ℝ (im ∘ f) z) = normSq (deriv f z) := by
  change wedge (fderiv ℝ (reCLM ∘ f) z) (fderiv ℝ (imCLM ∘ f) z) = _
  rw [fderiv_comp _ reCLM.differentiableAt (h.restrictScalars ℝ),
    fderiv_comp _ imCLM.differentiableAt (h.restrictScalars ℝ),
    reCLM.fderiv,imCLM.fderiv,change,jacobian h]
  simp [wedge]


def curl (a : ℂ → Cov) (z : ℂ) := fderiv ℝ a z 1 I - fderiv ℝ a z I 1
variable {a b : ℂ → Cov} {z : ℂ} {f g : ℂ → ℝ}

theorem curl_add (h : DifferentiableAt ℝ a z) (k : DifferentiableAt ℝ b z) :
    curl (a+b) z=curl a z+curl b z := by
  unfold curl
  rw [fderiv_add h k]
  simp only [add_apply];ring

theorem curl_sub (h : DifferentiableAt ℝ a z) (k : DifferentiableAt ℝ b z) :
    curl (a-b) z=curl a z-curl b z := by
  unfold curl
  rw [fderiv_sub h k]
  simp only [sub_apply];ring

theorem curl_smul (h : DifferentiableAt ℝ f z) (k : DifferentiableAt ℝ a z) :
    curl (fun x => f x • a x) z = f z*curl a z + wedge (fderiv ℝ f z) (a z) := by
  unfold curl wedge
  rw [fderiv_fun_smul h k]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

theorem curl_d (h : ContDiffAt ℝ 2 f z) : curl (fderiv ℝ f) z=0 :=
  sub_eq_zero.mpr ((h.isSymmSndFDerivAt (by simp)).eq _ _)

theorem curl_cont (h : ContDiffAt ℝ 1 a z) : ContinuousAt (curl a) z := by
  have k := (h.fderiv_right (m:=0) (by simp)).continuousAt
  exact ((k.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
    ((k.clm_apply continuousAt_const).clm_apply continuousAt_const)

theorem differential (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
  h.fderiv_right (by norm_num)

def contact (u f g : ℂ → ℝ) : ℂ → Cov :=
  fderiv ℝ u + (fun x => f x • fderiv ℝ g x) - (fun x => g x • fderiv ℝ f x)

theorem contact_curl {u : ℂ → ℝ} (p : ContDiffAt ℝ 2 u z) (h : ContDiffAt ℝ 2 f z)
    (k : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (contact u f g) z ∧ curl (contact u f g) z=2*wedge (fderiv ℝ f z) (fderiv ℝ g z) := by
  have hu := differential p
  have a : ContDiffAt ℝ 1 (fun x => f x • fderiv ℝ g x) z :=
     (h.of_le (by norm_num : (1:ℕ∞ω)≤2)).smul (differential k)
  have b : ContDiffAt ℝ 1 (fun x => g x • fderiv ℝ f x) z :=
     (k.of_le (by norm_num : (1:ℕ∞ω)≤2)).smul (differential h)
  refine ⟨(hu.add a).sub b,?_⟩
  unfold contact
  have ha := a.differentiableAt one_ne_zero
  have hb := b.differentiableAt one_ne_zero
  have hc := hu.differentiableAt one_ne_zero
  rw [curl_sub (hc.add ha) hb,curl_add hc ha,
    curl_smul (h.differentiableAt (by norm_num)) ((differential k).differentiableAt one_ne_zero),
    curl_smul (k.differentiableAt (by norm_num)) ((differential h).differentiableAt one_ne_zero),
    curl_d p,curl_d h,curl_d k]
  unfold wedge
  ring

end SharpPeriods.PureSurface
