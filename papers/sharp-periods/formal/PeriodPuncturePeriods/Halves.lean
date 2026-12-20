module

public import PeriodPuncturePeriods.Slit

@[expose] public section

/-!
# Each semicircle lies in its slit chart
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]


theorem phase_first (t : I) : phase (first t)=Complex.exp (((t.val*Real.pi:ℝ):ℂ)*Complex.I) := by
  change Complex.exp (((t.val/2:ℝ):ℂ)*turn) = _
  congr 1
  unfold turn
  push_cast
  ring

theorem phase_last (t : I) : phase (last t)= -phase (first t) := by
  change Complex.exp ((((1+t.val)/2:ℝ):ℂ)*turn) = _
  have e : (((1+t.val)/2:ℝ):ℂ)*turn=(Real.pi:ℂ)*Complex.I+((t.val*Real.pi:ℝ):ℂ)*Complex.I := by
    unfold turn
    push_cast
    ring
  rw [e,Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul,phase_first]

theorem phase_positive (t : I) : 0≤(phase (first t)).im := by
  rw [phase_first]
  simp only [Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,sub_zero,add_zero,Real.exp_zero,one_mul]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_pos.le)
    (mul_le_of_le_one_left Real.pi_pos.le t.2.2)

namespace Radius

variable {i : Fin n} (s : Radius a i)

theorem positive_side (t : I) : s.point (first t) ∈ up (a i) := by
  have h : (a i).im ≤ (s.point (first t)).im := by
    simp only [point,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg s.positive.le (phase_positive t))
  rw [up_iff]
  rcases h.eq_or_lt with q | q
  · exact .inl fun p => s.avoids _ i (Complex.ext p q.symm)
  exact .inr q

theorem negative_side (t : I) : s.point (last t) ∈ down (a i) := by
  have h : (s.point (last t)).im ≤ (a i).im := by
    simp only [point,phase_last,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.neg_im,mul_neg]
    exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg s.positive.le (phase_positive t)))
  rw [down_iff]
  rcases h.eq_or_lt with q | q
  · exact .inl fun p => s.avoids _ i (Complex.ext p q)
  exact .inr q

theorem east : (a i).re < (s.loop 0).val.re := by
  change _ < (s.point 0).re
  simpa [point] using s.positive

theorem west : (s.loop (first 1)).val.re < (a i).re := by
  change (s.point (first 1)).re < _
  rw [point,PathCocycles.midpoint,phase_last,first_zero,phase_origin]
  simpa using s.positive

end Radius


end SharpPeriods.PuncturePeriods
