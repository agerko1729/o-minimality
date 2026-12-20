module

public import PeriodPathIntegral.Derivative
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

/-!
# The logarithmic period is the ordinary interval integral
-/

noncomputable section

namespace SharpPeriods.PathIntegral

open Set Function MeasureTheory Filter PathCocycles
open scoped Topology
set_option autoImplicit false


variable (p : Arc ℂ) (h : ∀ a,p a≠0) (f d : ℝ → ℂ) (e : ∀ a : unitInterval,f a=p a)
include h e

theorem formula {s : Set ℝ} (hs : s.Countable) (hf : ∀ x ∈ Ioo 0 1 \ s,HasDerivAt f (d x) x)
    (hd : IntervalIntegrable d volume 0 1) :
    IntervalIntegrable (fun x => d x/f x) volume 0 1 ∧
      (∫ x in (0:ℝ)..1,d x/f x)=increment p := by
  obtain ⟨v,hv⟩ := arc_logs p h
  let g := ContinuousMap.IccExtend zero_le_one v
  have a (t : unitInterval) : g t.val=v t := Set.IccExtend_of_mem _ _ t.property
  have b (x : ℝ) (hx : x∈Icc 0 1) : Complex.exp (g x)=f x :=
    ((congrArg Complex.exp (a ⟨x,hx⟩)).trans (hv _)).trans (e _).symm
  have c : ContinuousOn (fun x => (f x)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    apply ((Complex.continuous_exp.comp g.continuous).inv₀
      (fun _ => Complex.exp_ne_zero _)).continuousOn.congr
    exact fun x hx => congrArg Inv.inv (b x hx).symm
  have i : IntervalIntegrable (fun x => d x/f x) volume 0 1 := by
    simp only [div_eq_mul_inv]
    exact hd.mul_continuousOn c
  refine ⟨i,?_⟩
  rw [hv.increment_eq,← a 1,← a 0]
  apply integral_eq_of_hasDerivAt_off_countable_of_le _ _ zero_le_one hs g.continuous.continuousOn _ i
  intro x hx
  exact logarithm (hf x hx) g.continuous.continuousAt
    (Filter.mem_of_superset (Icc_mem_nhds hx.1.1 hx.1.2) (fun y hy => b y hy))


end SharpPeriods.PathIntegral
