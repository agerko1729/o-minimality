module

public import Speissegger.Boundary.Spiral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The time at which the growing radius permits a given hit -/

@[expose] public section
noncomputable section
open Set Real
namespace Speissegger.Boundary

set_option autoImplicit false

def size (ε : ℝ) := 1+ε+ε^2
def time (ε : ℝ) := log (size ε) / ε^2

variable {ε t s : ℝ}

lemma size_large (h : 0 < ε) : 1 < size ε := by unfold size; nlinarith

lemma time_pos (h : 0 < ε) : 0 < time ε :=
  div_pos (log_pos (size_large h)) (sq_pos_of_pos h)

theorem at_time (h : 0 < ε) : radius ε (time ε) = size ε := by
  unfold radius time
  rw [mul_div_cancel₀ _ (pow_ne_zero _ h.ne')]
  exact exp_log (zero_lt_one.trans (size_large h))

lemma radius_mono (h : 0 < ε) : StrictMono (radius ε) :=
  fun _ _ hst => exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst (sq_pos_of_pos h))

theorem hit_iff (h : 0 < ε) :
    path ε t = outlet (ε^2) ↔ t = time ε ∧ cos t = -1 := by
  constructor
  · intro he
    have hx : ε + radius ε t * cos t = -1-ε^2 := congrArg Prod.fst he
    have hs : sin t = 0 := (mul_eq_zero.mp (congrArg Prod.snd he)).resolve_left (exp_ne_zero _)
    rcases sin_eq_zero_iff_cos_eq.mp hs with hc | hc
    · rw [hc,mul_one] at hx
      have hr : 0 < radius ε t := exp_pos _
      exfalso
      nlinarith
    refine ⟨(radius_mono h).injective ?_,hc⟩
    rw [at_time h]
    rw [hc,mul_neg_one] at hx
    unfold size
    linarith
  rintro ⟨rfl,hc⟩
  have hs := sin_eq_zero_iff_cos_eq.mpr (.inr hc)
  simp only [path,outlet,at_time h,hc,hs,mul_neg_one,mul_zero]
  unfold size
  congr 1
  ring

/-- Consecutive zeros of sine are separated by more than one. -/
lemma separated (hst : s < t) (hs : sin s = 0) (ht : sin t = 0) : s+1 ≤ t := by
  by_contra! h
  have hz : sin (t-s) = 0 := by rw [sin_sub,hs,ht,zero_mul,mul_zero,sub_zero]
  have he := (sin_eq_zero_iff_of_lt_of_lt (by linarith [two_le_pi]) (by linarith [two_le_pi])).mp hz
  linarith

theorem early (h : 0 < ε) (ht : t+1 ≤ time ε) : radius ε t ≤ 1+ε := by
  have he : radius ε (t+1) = radius ε t * exp (ε^2) := by
    simp only [radius,mul_add,mul_one,exp_add]
  have hu := (radius_mono h).monotone ht
  rw [he,at_time h] at hu
  by_contra! hh
  have hb : (1+ε)*(ε^2+1) < radius ε t * exp (ε^2) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hh (by positivity))
      (mul_le_mul_of_nonneg_left (add_one_le_exp (ε^2)) (exp_pos _).le)
  unfold size at hu
  nlinarith [pow_pos h 3]

theorem no_early_hit (h : 0 < ε) (hc : cos (time ε) = -1) (ht : t < time ε)
    {k : ℝ} (hk : 0 < k) : path ε t ≠ outlet k := by
  intro he
  have hx : ε + radius ε t * cos t = -1-k := congrArg Prod.fst he
  have hs : sin t = 0 := (mul_eq_zero.mp (congrArg Prod.snd he)).resolve_left (exp_ne_zero _)
  have hb := early h (separated ht hs (sin_eq_zero_iff_cos_eq.mpr (.inr hc)))
  have hp : 0 < radius ε t := exp_pos _
  rcases sin_eq_zero_iff_cos_eq.mp hs with h₁ | h₁ <;> rw [h₁] at hx <;> linarith

end Speissegger.Boundary
