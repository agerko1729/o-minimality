module

public import Speissegger.Question
public import Speissegger.Regular
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The right-half-plane formula and real-coefficient expansions -/

@[expose] public section
noncomputable section
open Set Filter Function Topology Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Question


lemma root_eq {w : ℂ} (hw : 0 < w.re) : 0 < (Complex.sqrt w).re ∧ (Complex.sqrt w)^2 = w := by
  constructor
  · rw [Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_pos.mpr (by positivity)
  simp [Complex.sqrt]

theorem quadratic_eq (C : ℝ) : quadratic C = Regular.quadratic C := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hv : 0 < (1+w).re := by
      change 0 < w.re at hw
      simp only [Complex.add_re,Complex.one_re]
      linarith
    exact ⟨w,Complex.sqrt (1+w),hw,(root_eq hv).1,(root_eq hv).2,rfl⟩
  rintro ⟨w,a,hw,ha,h₁,rfl⟩
  refine ⟨w,hw,?_⟩
  have hv : 0 < (1+w).re := by simp only [Complex.add_re,Complex.one_re]; linarith
  have he := (Regular.root_right hv).unique (root_eq hv) ⟨ha,h₁⟩
  exact congrArg (fun b : ℂ => w + C*b) he

def DulacSeries.complex (s : DulacSeries) : Regular.Series where
  rate := s.exponent
  positive := s.positive
  strict := s.increasing
  large := s.divergent
  coeff j := (s.polynomial j).map (algebraMap ℝ ℂ)

lemma DulacSeries.trunc (s : DulacSeries) (n : ℕ) (z : ℂ) :
    s.complex.trunc (n+1) z = s.partialSum n z := by
  simp only [Regular.Series.trunc,Regular.Series.term,partialSum,complex,Polynomial.eval_map]

lemma region_open (D : ℝ) (k : ℕ) : IsOpen (Regular.region D k) := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_const.mul (continuous_norm.pow k)) (Complex.continuous_re.pow (k+1)))

theorem Expansion.definable {f : ℝ → ℝ} {C : ℝ} {G : ℂ → ℂ} {s : DulacSeries}
    (h : Expansion f C G s) : ∃ δ > 0, DefMap sourceAtoms (Ioo 0 δ) f := by
  obtain ⟨hC,hG,hr,he⟩ := h
  obtain ⟨D,hD⟩ := Regular.quadratic_inner C hC
  rw [← quadratic_eq] at hD
  apply Regular.HasExpansion.definable
  refine ⟨D,1,s.complex,G,⟨(hG.mono hD).analyticOnNhd (region_open D 1),?_⟩,hr⟩
  intro n
  obtain ⟨R,hR⟩ := he n 1 zero_lt_one
  refine ⟨R,fun z hz hv => ?_⟩
  rw [s.trunc]
  exact (hR z (hD hz) hv).trans_eq (one_mul _)

theorem AlmostRegular.germ {f : ℝ → ℝ} (h : AlmostRegular f) : f ∈ germs := by
  obtain ⟨ε,_,δ,_,_,_,_,C,G,s,he,_⟩ := h
  exact .inr ⟨C,G,s,he⟩

end Speissegger.Question
