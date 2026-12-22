module

public import Speissegger.Descent.Taylor

/-!
# Depression of an analytic kernel at any positive finite order

An analytic change of centre removes the penultimate Taylor coefficient
identically. For a simple zero this just tracks the moving zero.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior
namespace Speissegger.Descent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {v : ℝ} {F : E × ℝ → ℝ} {k : ℕ}


structure Depressed (F : E × ℝ → ℝ) (p : E) (v : ℝ) (k : ℕ) where
  center : E → ℝ
  coeff : Fin k → E → ℝ
  tail : E × ℝ → ℝ
  analytic_center : AnalyticAt ℝ center p
  analytic_coeff : ∀ i, AnalyticAt ℝ (coeff i) p
  analytic_tail : AnalyticAt ℝ tail (p,0)
  value : center p = v
  lower : ∀ i, coeff i p = 0
  penultimate : ∀ i, i.val + 1 = k → coeff i = 0
  unit : tail (p,0) ≠ 0
  identity : ∀ᶠ w in 𝓝 (p,(0:ℝ)), F (w.1, center w.1 + w.2) =
    (∑ i, coeff i w.1 * w.2 ^ i.val) + w.2 ^ k * tail w

theorem Order.depress [CompleteSpace E] (ho : Order F p v k) (ha : AnalyticAt ℝ F (p,v))
    (hk : 0 < k) : Nonempty (Depressed F p v k) := by
  obtain ⟨a,ha',hh,hz⟩ := ho.center ha hk
  let G := fun w : E × ℝ => F (w.1, a w.1 + w.2)
  have hG : AnalyticAt ℝ G (p,0) := ha.comp_of_eq
    (analyticAt_fst.prod ((ha'.comp_of_eq analyticAt_fst rfl).add analyticAt_snd)) (by simp [hh])
  have hc (i : ℕ) (q : E) : coefficient G i q = jet F i (q,a q) / i.factorial := by
    change iteratedDeriv i (fun t => F (q,a q + t)) 0 / _ = _
    rw [iteratedDeriv_comp_const_add i (fun t => F (q,t)) (a q)]
    simp only [add_zero, jet]
  obtain ⟨H,hH,he⟩ := taylor hG k
  have hunit : H (p,0) ≠ 0 := by
    rw [← (tail_value hH he).self_of_nhds, hc, hh]
    exact div_ne_zero ho.active (by exact_mod_cast Nat.factorial_ne_zero k)
  let b (i : Fin k) : E → ℝ := if i.val + 1 = k then 0 else coefficient G i.val
  have hb (i : Fin k) : b i =ᶠ[𝓝 p] coefficient G i.val := by
    by_cases hi : i.val + 1 = k
    · have h' : i.val = k - 1 := by omega
      filter_upwards [hz] with q hq
      rw [show b i = 0 from ite_eq_left hi, Pi.zero_apply, hc, h', hq, zero_div]
    exact EventuallyEq.of_eq (ite_eq_right hi)
  refine ⟨⟨a, b, H, ha', fun i => (coefficient_analytic hG i.val).congr (hb i).symm,
     hH, hh, ?_, fun _ hi => ite_eq_left hi, hunit, ?_⟩⟩
  · intro i
    rw [(hb i).eq_of_nhds, hc, hh, ho.lower i.val i.isLt, zero_div]
  have hs : ∀ᶠ q in 𝓝 p, ∀ i, b i q = coefficient G i.val q := eventually_all.mpr hb
  filter_upwards [he, continuousAt_fst.tendsto.eventually hs] with w hw hs
  simp only [hs]
  exact hw

end Speissegger.Descent
