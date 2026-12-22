module

public import Speissegger.Terminal.State
public import Speissegger.Terminal.Asymptotic
public import Hilbert16.Interior.SceneJoint

@[expose] public section

/-! # Rational weights in the logarithmic time and affine state -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal

variable {α ι : Type} {U : Generic α} (C : Clock U) (D : State U)

def array (t : ι → Base.Term α) (w : ι → ℚ) : Array2 α ι :=
  ⟨fun p i => (t i).coefficient p (C.center p),fun i => (t i).weight,w⟩

theorem eval_array (t : ι → Base.Term α) (w : ι → ℚ) :
    ∀ᶠ x in U.tested, ∀ i, (array C t w).eval x.1 (C.log x) (D.v x) i =
      C.value (t i) (project x) * ↑(|D.z x|^(w i:ℝ)) := by
  filter_upwards [U.from_base.eventually C.positive, D.nonzero] with x ht hz i
  change 0 < C.τ (project x) at ht
  simp only [Array2.eval,array,Real.exp_add,Clock.value,Base.Term.eval,
    Real.rpow_def_of_pos ht,Real.rpow_def_of_pos (abs_pos.mpr hz),Real.log_abs,Clock.log,
    State.v,Complex.ofReal_mul,mul_comm (Real.log _)]
  exact (mul_assoc ..).symm

variable [Fintype ι] {C} {g : ι → RealAt α} (S : Scheme C (fun i t => (g i t : ℂ)))

theorem power_limit (i : ι) (w : ℚ) {l : ℝ}
    (h : Tendsto (fun x => g i (project x)*|D.z x|^(w:ℝ)) U.tested (𝓝 l)) :
    Tendsto (fun x => C.value (S.output i) (project x)*↑(|D.z x|^(w:ℝ)))
      U.tested (𝓝 ((l:ℂ)/S.shape S.point i)) := by
  have hu := (analyticAt_pi_iff.mp S.analytic i).continuousAt.tendsto.comp S.lim
  have he := ((Complex.continuous_ofReal.tendsto l).comp h).div hu (S.margin i)
  refine he.congr' ?_
  filter_upwards [U.from_base.eventually S.formula,hu.eventually_ne (S.margin i)] with x hx hn
  simp only [Function.comp_apply] at hn ⊢
  refine (div_eq_iff hn).mpr ?_
  rw [Function.comp_apply,Complex.ofReal_mul,hx i]
  exact mul_right_comm _ _ _

theorem power_vanish (hS : S.full) (i : ι) (w : ℚ) {l : ℝ}
    (h : Tendsto (fun x => g i (project x)*|D.z x|^(w:ℝ)) U.tested (𝓝 l))
    (hv : w ≠ 0 → l = 0) (hw : ¬ ((S.output i).weight = 0 ∧ w = 0)) :
    (l:ℂ)/S.shape S.point i = 0 := by
  by_cases hz : w = 0
  · have he := (power_limit D S i w h).mono_left U.tested_le
    simp only [hz,Rat.cast_zero,Real.rpow_zero,Complex.ofReal_one,mul_one] at he
    exact hS.2 i (fun h => hw ⟨h,hz⟩) _ he
  simp [hv hz]

theorem real_gain (i : ι) (e : Bool) (hg : ∀ᶠ t in U.base, 0 < sign e*g i t) :
    ∀ᶠ x in U.tested, 0 < sign e*coeff S i x.1 ∧
      C.offset (project x)*g i (project x) =
        (sign e * coeff S i x.1 * Real.exp ((((S.output i).weight : ℝ)+1)*C.log x)) *
          (sign C.direction * sign e / relative S i (S.args (project x))) := by
  have hu := (relative_analytic S i).continuousAt.tendsto.comp S.lim
  rw [relative_one] at hu
  filter_upwards [U.from_base.eventually C.positive,U.from_base.eventually C.abs_eq,
    U.from_base.eventually hg,hu.eventually_const_lt zero_lt_one,size_tested S i]
    with x ht ha hp hr hs
  change 0 < C.τ (project x) at ht
  change C.τ (project x) = |C.offset (project x)| at ha
  change 0 < relative S i (S.args (project x)) at hr
  change g i (project x) * relative S i (S.args (project x)) =
    coeff S i x.1 * |C.offset (project x)|^((S.output i).weight:ℝ) at hs
  rw [← ha] at hs
  have h₁ : C.offset (project x) = sign C.direction*C.τ (project x) := by
    rw [Clock.τ,side_mul,← mul_assoc,sign_inv,one_mul]; rfl
  have h₂ : Real.exp ((((S.output i).weight:ℝ)+1)*C.log x) =
      C.τ (project x)^((S.output i).weight:ℝ) * C.τ (project x) := by
    rw [add_mul,one_mul,Real.exp_add,Clock.log,Real.exp_log ht,Real.rpow_def_of_pos ht,mul_comm (Real.log _)]
  constructor
  · apply pos_of_mul_pos_left _ (Real.rpow_pos_of_pos ht ((S.output i).weight:ℝ)).le
    rw [mul_assoc,← hs,← mul_assoc]
    exact mul_pos hp hr
  rw [h₁,h₂,mul_assoc (sign e) (coeff S i x.1),← mul_assoc (coeff S i x.1),← hs]
  cases e <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> field_simp

end Speissegger.Terminal
