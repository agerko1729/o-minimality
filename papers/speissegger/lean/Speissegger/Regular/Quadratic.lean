module

public import Speissegger.Regular.Expansion
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The standard quadratic domain

The image of the right half-plane under w ↦ w + C √(1+w) contains a
quadratic inner region. We describe the square root algebraically, selecting
the unique root with positive real part.
-/

@[expose] public section
noncomputable section
open Function Set Filter Topology
namespace Speissegger.Regular

def quadratic (C : ℝ) : Set ℂ :=
  {z | ∃ w a : ℂ, 0 < w.re ∧ 0 < a.re ∧ a^2 = 1+w ∧ z = w + C*a}

lemma root_right {z : ℂ} (hz : 0 < z.re) : ∃! a : ℂ, 0 < a.re ∧ a^2 = z := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
  have h : a.re ≠ 0 := by
    intro he
    rw [← ha, pow_two, Complex.mul_re, he] at hz
    nlinarith only [hz, sq_nonneg a.im]
  have hex : ∃ a : ℂ, 0 < a.re ∧ a^2 = z := by
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨-a, neg_pos.mpr h, (neg_sq _).trans ha⟩
    · exact ⟨a, h, ha⟩
  obtain ⟨a,hp,ha⟩ := hex
  refine ⟨a, ⟨hp,ha⟩, ?_⟩
  rintro y ⟨hy, he⟩
  have h₀ : (y - a) * (y + a) = 0 := by linear_combination he - ha
  rcases mul_eq_zero.mp h₀ with h | h
  · exact sub_eq_zero.mp h
  have ht := congrArg Complex.re h
  rw [Complex.add_re, Complex.zero_re] at ht
  linarith

lemma quadratic_inner (C : ℝ) (hC : 0 < C) : ∃ D : ℝ, region D 1 ⊆ quadratic C := by
  let c := C/2
  have hc : 0 < c := half_pos hC
  let D := 1 + C^2 * (2+c^2)
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨D, ?_⟩
  rintro z ⟨hx,hy⟩
  have hz := (zero_lt_one.trans_le hd).trans hx
  have hn : 1 ≤ ‖z‖ := (hd.trans hx.le).trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  let t := z + (↑(1+c^2 : ℝ) : ℂ)
  have he : t.re = z.re + 1 + c^2 := by simp only [t, Complex.add_re, Complex.ofReal_re]; ring
  obtain ⟨a, ⟨ha,ht⟩, _⟩ := root_right (z := t) (by rw [he]; positivity)
  have hu : c < a.re := by
    rw [← ht, pow_two, Complex.mul_re] at he
    nlinarith only [he, hc, ha, hz, sq_nonneg a.im]
  have hv : ‖a‖^2 ≤ (2+c^2) * ‖z‖ := by
    rw [← norm_pow, ht]
    have h := norm_add_le z (↑(1+c^2 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    exact h.trans (by nlinarith only [hn, mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hn)])
  have hw : C * ‖a‖ < z.re := by
    have hf := mul_le_mul_of_nonneg_left hv (sq_nonneg C)
    simp only [pow_one] at hy
    change (1 + C^2 * (2+c^2)) * ‖z‖ < z.re^2 at hy
    have hf' : (C * ‖a‖)^2 < z.re^2 := by rw [mul_pow]; linarith only [hf, hy, hn]
    exact (sq_lt_sq₀ (by positivity) hz.le).mp hf'
  let b := a - (c:ℂ)
  let w := z - C*b
  have hb : 0 < b.re := sub_pos.mpr hu
  have hh : b.re ≤ ‖a‖ :=
    (sub_le_self _ hc.le).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  refine ⟨w, b, ?_, hb, ?_, (sub_add_cancel _ _).symm⟩
  · simp only [w, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hh hC.le).trans_lt hw)
  have hC' : (C:ℂ) = 2 * c := by unfold c; push_cast; ring
  unfold w b
  rw [hC']
  unfold t at ht
  push_cast at ht
  linear_combination ht

/-- The standard quadratic continuation and the asymptotics used in the
almost regular germ conjecture. The coefficient and image assumptions of
the course are unnecessary. -/
def QuadraticExpansion (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (s : Series) (G : ℂ → ℂ), 0 < C ∧ AnalyticOnNhd ℂ G (quadratic C) ∧
    (∀ᶠ t : ℝ in atTop, G t = (f (Real.exp (-t)) : ℂ)) ∧
    ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ z ∈ quadratic C, R ≤ z.re →
      ‖G z - s.trunc (j+1) z‖ ≤ ε * Real.exp (-s.rate j * z.re)

/-- The more general class using sublinear power domains. -/
def HasExpansion (f : ℝ → ℝ) : Prop :=
  ∃ (D : ℝ) (k : ℕ) (s : Series) (G : ℂ → ℂ), s.Represents D k G ∧
    ∀ᶠ t : ℝ in atTop, G t = (f (Real.exp (-t)) : ℂ)

lemma QuadraticExpansion.hasExpansion {f : ℝ → ℝ} (h : QuadraticExpansion f) : HasExpansion f := by
  obtain ⟨C,s,G,hp,ha,hr,hb⟩ := h
  obtain ⟨D,hD⟩ := quadratic_inner C hp
  refine ⟨D,1,s,G,⟨ha.mono hD, ?_⟩,hr⟩
  intro j
  obtain ⟨R,hR⟩ := hb j 1 zero_lt_one
  exact ⟨R, fun z hz hv => by simpa only [one_mul] using hR z (hD hz) hv⟩

end Speissegger.Regular
