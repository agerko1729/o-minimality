module

public import Speissegger.Descent.Jets

/-!
# Analytic Taylor division with parameters

One analytic division per degree suffices. Evaluating the independent
state derivatives at zero identifies each jointly analytic coefficient.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior
namespace Speissegger.Descent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {v : ℝ} {F : E × ℝ → ℝ} {k : ℕ}


lemma past {m j : ℕ} (h : m < j) (x : ℝ) :
    iteratedDeriv j (fun z : ℝ => z^m) x = 0 := by
  rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero, zero_mul]

lemma low_analytic (a : Fin k → ℝ) (x : ℝ) : AnalyticAt ℝ (fun z => ∑ i, a i * z^i.val) x :=
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_id.fun_pow i.val)

lemma past_low (a : Fin k → ℝ) {j : ℕ} (h : k ≤ j) (x : ℝ) :
    iteratedDeriv j (fun z : ℝ => ∑ i, a i * z^i.val) x = 0 := by
  rw [iteratedDeriv_fun_sum (by intros; fun_prop)]
  exact Finset.sum_eq_zero fun i _ => by
    rw [iteratedDeriv_const_mul_field, past (i.isLt.trans_le h), mul_zero]

lemma jet_remainder {f g : ℝ → ℝ} (a : Fin k → ℝ) (hg : AnalyticAt ℝ g 0)
    (he : f =ᶠ[𝓝 0] (fun x => (∑ i, a i * x^i.val) + x^k * g x)) :
    iteratedDeriv k f 0 = k.factorial * g 0 := by
  have hh : AnalyticAt ℝ (fun x : ℝ => x^k) 0 := analyticAt_id.fun_pow _
  rw [he.iteratedDeriv_eq, iteratedDeriv_fun_add (low_analytic a 0).contDiffAt (hh.fun_mul hg).contDiffAt,
    past_low a le_rfl, zero_add, iteratedDeriv_fun_mul hh.contDiffAt hg.contDiffAt]
  rw [Finset.sum_eq_single k]
  · simp [Nat.descFactorial_self]
  · intro i hi hn
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right hn, Nat.cast_zero, mul_zero, zero_mul]
  · simp

def coefficient (F : E × ℝ → ℝ) (i : ℕ) (a : E) := jet F i (a,0) / i.factorial

lemma coefficient_analytic (ha : AnalyticAt ℝ F (p,0)) (i : ℕ) :
    AnalyticAt ℝ (coefficient F i) p :=
  ((jet_analytic i ha).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).div_const

lemma tail_value {G : E × ℝ → ℝ} (hG : AnalyticAt ℝ G (p,0))
    (he : ∀ᶠ x in 𝓝 (p,(0:ℝ)), F x = (∑ i : Fin k, coefficient F i.val x.1 * x.2^i.val) + x.2^k * G x) :
    ∀ᶠ a in 𝓝 p, coefficient F k a = G (a,0) := by
  have ht : Tendsto (fun a => (a,(0:ℝ))) (𝓝 p) (𝓝 (p,0)) := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually hG.eventually_analyticAt, ht.eventually he.eventually_nhds] with a hG he
  have hi : AnalyticAt ℝ (fun x : ℝ => (a,x)) 0 := analyticAt_const.prod analyticAt_id
  have hv : jet F k (a,0) = k.factorial * G (a,0) :=
    jet_remainder (fun i => coefficient F i.val a) (hG.comp_of_eq hi rfl) (hi.continuousAt.tendsto.eventually he)
  rw [coefficient, hv, mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero k)]

theorem taylor (ha : AnalyticAt ℝ F (p,0)) (k : ℕ) :
    ∃ G : E × ℝ → ℝ, AnalyticAt ℝ G (p,0) ∧
      ∀ᶠ x in 𝓝 (p,(0:ℝ)), F x = (∑ i : Fin k, coefficient F i.val x.1 * x.2^i.val) + x.2^k * G x := by
  induction k with
  | zero => exact ⟨F,ha,.of_forall fun _ => by simp⟩
  | succ k ih =>
    obtain ⟨G,hG,he⟩ := ih
    obtain ⟨H,hH,hf,_⟩ := Root.divide hG
    refine ⟨H, hH, ?_⟩
    filter_upwards [he, hf, continuousAt_fst.tendsto.eventually (tail_value hG he)] with x he hf hv
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [he, hf, ← hv, pow_succ]
    ring

end Speissegger.Descent
