module

public import PeriodCurveComparison.Rectangle

@[expose] public section

/-!
# An isolated point on each upper vertical path
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Ladder
open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s)
variable (j : Index s)

def chosen : Edge s := (true,j,true)
def center := path C (chosen j) (1/2)
def parameter (z : ℂ) := (z-center C j) / base C true

theorem speed_ne : base C true ≠ 0 := by
  intro e
  have h := imag_xy C 0 (H C)
  change (C.turn * base C true).im = H C at h
  rw [e,mul_zero,Complex.zero_im] at h
  exact (pos C).ne h

theorem center_eq : center C j = xy C (C.value j) (H C/2) := by
  simp only [center,chosen,vertical,height,↓reduceIte]
  congr 1; ring

theorem on_axis (t : ℝ) : parameter C j (path C (chosen j) t) = (↑(t-1/2) : ℂ) := by
  unfold parameter center path
  rw [div_eq_iff (speed_ne C)]
  change _ = (↑(t-1/2) : ℂ) * speed C (chosen j)
  push_cast
  ring

theorem off_axis {e : Edge s} (h : e ≠ chosen j) {t : ℝ} (ht : 0 ≤ t) :
    parameter C j (path C e t) ≠ 0 := by
  apply div_ne_zero _ (speed_ne C)
  apply sub_ne_zero.mpr
  rw [center_eq]
  rcases e with ⟨u,i,b⟩
  cases b
  · rw [horizontal]
    intro he
    have eq := congrArg (fun z => (C.turn*z).im) he
    simp only [imag_xy] at eq
    cases u <;> simp [height] at eq <;> linarith [pos C]
  · rw [vertical]
    intro he
    have eq := congrArg (fun z => (C.turn*z).im) he
    simp only [imag_xy] at eq
    cases u
    · have hx := mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr (pos C).le)
      change t * (- H C) = H C/2 at eq
      linarith [pos C]
    · have er := congrArg (fun z => (C.turn*z).re) he
      simp only [real_xy] at er
      exact h (by rw [C.distinct er]; rfl)

def pole (d : ℝ) := xy C (C.value j - H C * d) (H C/2)

theorem pole_eq (d : ℝ) : pole C j d = center C j + base C true * ((d:ℂ) * Complex.I) := by
  rw [pole,center_eq]
  simp only [base,height,↓reduceIte,xy,Complex.ofReal_zero,zero_add]
  push_cast
  field_simp [C.turn_ne]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem near_pole : ∀ᶠ d in 𝓝[≠] (0:ℝ), pole C j d ∈ Runge.good (trace C) s := by
  have he : ∀ᶠ d in 𝓝[≠] (0:ℝ), ∀ i, C.value j - H C*d ≠ C.value i := by
    apply eventually_all.mpr
    intro i
    by_cases h : i = j
    · subst i
      filter_upwards [self_mem_nhdsWithin] with d hd
      exact fun e => mul_ne_zero (pos C).ne' hd (sub_eq_self.mp e)
    · have hc : Continuous (fun d : ℝ => C.value j - H C*d) := by fun_prop
      have hx : C.value j - H C*0 ≠ C.value i := by simpa using C.distinct.ne (Ne.symm h)
      exact (hc.continuousAt.eventually_ne hx).filter_mono nhdsWithin_le_nhds
  exact he.mono fun d hd => movable C hd (by rw [abs_of_pos (half_pos (pos C))]; linarith [pos C])

end Ladder

end SharpPeriods.CurveComparison
