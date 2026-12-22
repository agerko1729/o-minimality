module

public import Hilbert16.Interior.Division

@[expose] public section

/-! # Analytic functions of the two roots of a quadratic -/

noncomputable section
open Set Filter Hilbert16.Weierstrass
open scoped Topology
namespace Speissegger.Prepare

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two coefficients are analytic functions of the auxiliary
parameters, the product of the roots, and their sum. -/
theorem quadratic_trace {b : E} {f : E × (ℝ × ℝ) → ℝ}
    (hf : AnalyticAt ℝ f (b, (0, 0))) :
    ∃ A B : (E × ℝ) × ℝ → ℝ, AnalyticAt ℝ A ((b, 0), 0) ∧
      AnalyticAt ℝ B ((b, 0), 0) ∧ ∀ᶠ p in 𝓝 (b, ((0, 0) : ℝ × ℝ)),
        f p = A ((p.1, p.2.1 * p.2.2), p.2.1 + p.2.2) +
          p.2.1 * B ((p.1, p.2.1 * p.2.2), p.2.1 + p.2.2) := by
  let c : (E × ℝ) × ℝ → Coeffs 2 := fun v => ![v.1.2, -v.2]
  have hc : AnalyticAt ℝ c ((b, 0), 0) := by
    refine AnalyticAt.pi fun i => ?_
    fin_cases i
    · exact analyticAt_snd.comp analyticAt_fst
    · exact analyticAt_snd.neg
  have hc₀ : c ((b, 0), 0) = 0 := by ext i; fin_cases i <;> simp [c]
  let g : (((E × ℝ) × ℝ) × ℝ) → E × (ℝ × ℝ) :=
    fun p => (p.1.1.1, (p.2, p.1.2 - p.2))
  have hg : AnalyticAt ℝ g (((b, 0), 0), 0) :=
    ((analyticAt_fst.comp analyticAt_fst).comp analyticAt_fst).prod
      (analyticAt_snd.prod ((analyticAt_snd.comp analyticAt_fst).sub analyticAt_snd))
  obtain ⟨d, v, hd, _, he⟩ := divide hc hc₀
    (hf.comp_of_eq hg (by simp [g]))
  let j : E × (ℝ × ℝ) → (((E × ℝ) × ℝ) × ℝ) :=
    fun p => (((p.1, p.2.1 * p.2.2), p.2.1 + p.2.2), p.2.1)
  have hj : Tendsto j (𝓝 (b, (0, 0))) (𝓝 (((b, 0), 0), 0)) := by
    have hh : Continuous j := by unfold j; fun_prop
    simpa [j] using hh.tendsto (b, (0, 0))
  refine ⟨fun x => d x 0, fun x => d x 1, analyticAt_pi_iff.mp hd 0,
    analyticAt_pi_iff.mp hd 1, ?_⟩
  filter_upwards [hj.eventually he] with p hp
  have hq : distinguished (c (j p).1) (j p).2 = 0 := by
    simp [distinguished, tailPoly, c, j, Fin.sum_univ_two]
    ring
  rw [hq, zero_mul, zero_add] at hp
  simpa [tailPoly, g, j, Fin.sum_univ_two, mul_comm] using hp

end Speissegger.Prepare
