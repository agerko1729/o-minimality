module

public import PeriodAlgebraicBundleLimits

@[expose] public section

/-! # Polynomial approximations to a step function on the unit interval -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open Filter
open scoped Topology
abbrev Time := AlgebraicBundleLimits.Unit
namespace Cutoff
def cubic (x : ℝ) := (3*x-x^3)/2
def iterate (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k+1 => cubic (iterate x k)
theorem up {x : ℝ} (hx : x∈Icc 0 1) : x≤cubic x := by
  unfold cubic
  nlinarith [mul_nonneg hx.1 (show 0≤1-x^2 by nlinarith [hx.1,hx.2])]
theorem bound {x : ℝ} (hx : x∈Icc 0 1) : cubic x≤1 := by
  unfold cubic;nlinarith [mul_nonneg (sq_nonneg (1-x)) (show 0≤x+2 by linarith [hx.1])]
theorem keep {x : ℝ} (hx : x∈Icc 0 1) (k : ℕ) : iterate x k ∈ Icc 0 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => exact ⟨ih.1.trans (up ih),bound ih⟩
theorem odd (x : ℝ) (k : ℕ) : iterate (-x) k = -iterate x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,iterate,ih];unfold cubic;ring
theorem positive {x : ℝ} (hx : 0<x) (hu : x≤1) : Tendsto (iterate x) atTop (𝓝 1) := by
  have h : ∀ k,iterate x k∈Icc 0 1 := keep ⟨hx.le,hu⟩
  have hm : Monotone (iterate x) := monotone_nat_of_le_succ (fun k => up (h k))
  have hb : BddAbove (range (iterate x)) := ⟨1,by rintro _ ⟨k,rfl⟩;exact (h k).2⟩
  let m := ⨆k,iterate x k
  have he : Tendsto (iterate x) atTop (𝓝 m) := tendsto_atTop_ciSup hm hb
  have e : Tendsto (fun k => iterate x (k+1)) atTop (𝓝 m) :=
    he.comp (tendsto_add_atTop_nat 1)
  have hc : Continuous cubic := by unfold cubic;fun_prop
  have hh : m = cubic m := tendsto_nhds_unique e ((hc.tendsto _).comp he)
  have hz : 0<m := hx.trans_le (le_ciSup hb 0)
  have eq : m*(1-m^2)=0 := by unfold cubic at hh; linarith
  have hg := (mul_eq_zero.mp eq).resolve_left hz.ne'
  have ht : m=1 := by nlinarith
  rwa [ht] at he


def value (a x : Time) (k : ℕ) := (1+iterate (a.val-x.val) k)/2
theorem bounded (a x : Time) (k : ℕ) : value a x k ∈ Icc 0 1 := by
  unfold value
  rcases le_total x.val a.val with h | h
  · have t := keep (x := a.val-x.val) ⟨sub_nonneg.mpr h,by linarith [x.prop.1,a.prop.2]⟩ k
    constructor <;> linarith [t.1,t.2]
  have t := keep (x := x.val-a.val) ⟨sub_nonneg.mpr h,by linarith [a.prop.1,x.prop.2]⟩ k
  rw [← neg_sub,odd]
  constructor <;> linarith [t.1,t.2]
theorem lower {a x : Time} (h : x < a) : Tendsto (value a x) atTop (𝓝 1) := by
  have t := positive (x := a.val-x.val) (sub_pos.mpr h) (by linarith [x.prop.1,a.prop.2])
  have u := (t.const_add 1).div_const 2
  norm_num at u;exact u
theorem upper {a x : Time} (h : a < x) : Tendsto (value a x) atTop (𝓝 0) := by
  have t := positive (x := x.val-a.val) (sub_pos.mpr h) (by linarith [a.prop.1,x.prop.2])
  have u := (t.neg.const_add 1).div_const 2
  norm_num at u
  unfold value
  simp only [← odd,neg_sub] at u
  exact u
end Cutoff

end SharpPeriods.AlgebraicBundleTruncation


end

/-! ## Truncated integrals with no mass on individual time levels -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open MeasureTheory Filter
open scoped Topology
namespace Portion
variable {X : Type} [MeasurableSpace X] (μ : Measure X) (t : X → Time) (d : X → ℂ)
def data (a : Time) (x : X) := if t x < a then d x else 0
def read (a : Time) := ∫ x,data t d a x ∂μ
def weight (a : Time) (k : ℕ) (x : X) := (Cutoff.value a (t x) k : ℂ) * d x
def Null := ∀ a,∀ᵐx∂μ,t x=a → d x=0
variable (h : Integrable d μ) (e : Null μ t d)
    (u : ∀ a k,AEStronglyMeasurable (weight t d a k) μ)
include e in
theorem approximate (a : Time) :
    ∀ᵐx∂μ,Tendsto (fun k => weight t d a k x) atTop (𝓝 (data t d a x)) := by
  filter_upwards [e a] with x hx
  unfold weight data
  rcases lt_trichotomy (t x) a with hl|hm|hr
  · have hv := ((Complex.continuous_ofReal.tendsto 1).comp (Cutoff.lower hl)).mul_const (d x)
    rw [Complex.ofReal_one,one_mul] at hv
    rw [ite_eq_left hl];exact hv
  · simp only [hx hm,mul_zero,ite_self];exact tendsto_const_nhds
  · have hv := ((Complex.continuous_ofReal.tendsto 0).comp (Cutoff.upper hr)).mul_const (d x)
    rw [Complex.ofReal_zero,zero_mul] at hv
    rw [ite_eq_right hr.not_gt];exact hv

include e h u in
theorem converges (a : Time) :
    Tendsto (fun k => ∫ x,weight t d a k x ∂μ) atTop (𝓝 (read μ t d a)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall (u a))
    (Eventually.of_forall fun k => Eventually.of_forall fun x => ?_) h.norm (approximate μ t d e a)
  have hs := Cutoff.bounded a (t x) k
  rw [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

include e h u in
theorem small : Tendsto (read μ t d) (𝓝 (0:Time)) (𝓝 0) := by
  have hm (a : Time) := aestronglyMeasurable_of_tendsto_ae atTop (u a) (approximate μ t d e a)
  have hb (a : Time) : ∀ᵐ x∂μ,‖data t d a x‖≤‖d x‖ := by
    filter_upwards [] with x
    unfold data;split <;> simp
  have he : ∀ᵐx∂μ,Tendsto (fun a => data t d a x) (𝓝 (0:Time)) (𝓝 (0:ℂ)) := by
    filter_upwards [e 0] with x hx
    have hl : ∀ᶠ a in 𝓝 (0:Time),data t d a x=0 := by
      rcases eq_or_lt_of_le (show 0≤t x from (t x).prop.1) with hg|hg
      · simp [data,hx hg.symm]
      filter_upwards [gt_mem_nhds hg] with a ha
      exact ite_eq_right ha.not_gt
    exact tendsto_const_nhds.congr' (hl.mono fun _ he => he.symm)
  have hv := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
    (Eventually.of_forall hb) h.norm he
  rw [integral_zero] at hv
  exact hv

include e in
theorem low {a : Time} (ht : ∀x,t x≤a) : read μ t d a=∫x,d x∂μ := by
  apply integral_congr_ae
  filter_upwards [e a] with x hx
  rcases (ht x).lt_or_eq with hl|he
  · exact ite_eq_left hl
  · simp [data,hx he]
theorem high {a : Time} (ht : ∀x,a≤t x) : read μ t d a=0 := by
  have he : data t d a=0 := funext fun x => ite_eq_right (ht x).not_gt
  rw [read,he];exact integral_zero _ _
end Portion

end SharpPeriods.AlgebraicBundleTruncation


end

/-! ## Realizing the polynomial weights in the base coordinate ring -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleSheet
namespace Cutoff
variable {K : Type} [CommRing K] [Algebra ℂ K] (t : K) (a : Time)
def lift : ℕ → K
  | 0 => algebraMap ℂ K (a.val : ℂ) - t
  | k+1 => (3*lift k-(lift k)^3)*algebraMap ℂ K (1/2)
def function (k : ℕ) := (1+lift t a k)*algebraMap ℂ K (1/2)
variable (x : Pt K) {b : Time} (h : x t=(b.val : ℂ))
include h in
theorem step (k : ℕ) : x (lift t a k) = (iterate (a.val-b.val) k : ℂ) := by
  induction k with
  | zero => rw [lift,map_sub,x.commutes,h,iterate,Complex.ofReal_sub];rfl
  | succ k ih =>
    rw [lift,map_mul,map_sub,map_mul,map_ofNat,map_pow,x.commutes,Algebra.algebraMap_self_apply,ih,iterate,cubic]
    push_cast
    ring
include h in
theorem eval (k : ℕ) : x (function t a k) = (value a b k : ℂ) := by
  rw [function,map_mul,map_add,map_one,x.commutes,Algebra.algebraMap_self_apply,step t a x h k,value]
  push_cast
  ring
end Cutoff

end SharpPeriods.AlgebraicBundleTruncation
