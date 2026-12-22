module

public import Speissegger.Descent.Taylor

/-!
# Order drops for a depressed polynomial with a lower term

The penultimate derivative detects every nonzero state. At the zero
state any active lower coefficient supplies a nonzero lower derivative.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior
namespace Speissegger.Descent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {v : ℝ} {F : E × ℝ → ℝ} {k : ℕ}


variable {a : Fin k → ℝ} {b x c : ℝ}

lemma poly_analytic (a : Fin k → ℝ) (b x : ℝ) : AnalyticAt ℝ (poly a b) x :=
  (low_analytic a x).add ((analyticAt_id.fun_pow k).mul analyticAt_const)

lemma poly_jet (a : Fin k → ℝ) (b x : ℝ) (j : ℕ) :
    iteratedDeriv j (poly a b) x =
      (∑ i, a i * iteratedDeriv j (fun t => t^i.val) x) + iteratedDeriv j (fun t => t^k) x * b := by
  have h : AnalyticAt ℝ (fun t => t^k * b) x := (analyticAt_id.fun_pow k).mul analyticAt_const
  unfold poly
  rw [iteratedDeriv_fun_add (low_analytic a x).contDiffAt h.contDiffAt, iteratedDeriv_mul_const_field,
    iteratedDeriv_fun_sum (by intros; fun_prop)]
  simp only [iteratedDeriv_const_mul_field]

lemma poly_jet_zero (a : Fin k → ℝ) (b : ℝ) (i : Fin k) :
    iteratedDeriv i.val (poly a b) 0 = a i * i.val.factorial := by
  rw [poly_jet, Finset.sum_eq_single i]
  · simp only [iteratedDeriv_fun_pow_zero, ↓reduceIte, ite_eq_right i.isLt.ne, Nat.cast_zero, zero_mul, add_zero]
  · intro j _ hn
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right (show i.val ≠ j.val from fun he => hn (Fin.ext he.symm)),
      Nat.cast_zero, mul_zero]
  · simp

lemma poly_jet_top (a : Fin k → ℝ) (b x : ℝ) :
    iteratedDeriv k (poly a b) x = k.factorial * b := by
  rw [poly_jet, Finset.sum_eq_zero (fun i _ => by rw [past i.isLt, mul_zero])]
  simp [Nat.descFactorial_self]

lemma poly_jet_before (hk : 0 < k) (ha : ∀ i, i.val + 1 = k → a i = 0) (b x : ℝ) :
    iteratedDeriv (k-1) (poly a b) x = (k.descFactorial (k-1) : ℝ) * x * b := by
  rw [poly_jet, Finset.sum_eq_zero]
  · rw [zero_add, iteratedDeriv_pow, show k - (k-1) = 1 by omega, pow_one]
  intro i _
  by_cases hh : i.val + 1 = k
  · rw [ha i hh, zero_mul]
  rw [past (show i.val < k-1 by omega), mul_zero]

theorem poly_drop (ha : a ≠ 0) (hp : ∀ i, i.val + 1 = k → a i = 0)
    (hb : b ≠ 0) (x : ℝ) : ∃ j < k, iteratedDeriv j (poly a b) x ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hn
    exact ha (funext hn)
  by_cases hx : x = 0
  · refine ⟨i.val, i.isLt, ?_⟩
    rw [hx, poly_jet_zero]
    exact mul_ne_zero hi (by exact_mod_cast Nat.factorial_ne_zero _)
  have hk : 0 < k := (Nat.zero_le _).trans_lt i.isLt
  refine ⟨k-1, by omega, ?_⟩
  rw [poly_jet_before hk hp]
  have hd : k.descFactorial (k-1) ≠ 0 := fun he => by
    have := Nat.descFactorial_eq_zero_iff_lt.mp he
    omega
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hd) hx) hb

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem order_drop (he : (fun t => F (p,t)) =ᶠ[𝓝 v] poly a b)
    (ha : a ≠ 0) (hp : ∀ i, i.val + 1 = k → a i = 0) (hb : b ≠ 0) :
    ∃ j < k, Order F p v j := by
  obtain ⟨j,hj,hn⟩ := poly_drop ha hp hb v
  change iteratedDeriv j (poly a b) v ≠ 0 at hn
  rw [← he.iteratedDeriv_eq] at hn
  obtain ⟨i,hi,ho⟩ := exists_order_le (F := F) hn
  exact ⟨i,hi.trans_lt hj,ho⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem order_corrected (he : (fun t => F (p,t)) =ᶠ[𝓝 v] (fun t => poly a b t - c * t))
    (hk : 2 ≤ k) (hb : b ≠ 0) : ∃ j ≤ k, Order F p v j := by
  refine exists_order_le ?_
  change iteratedDeriv k (fun t => F (p,t)) v ≠ 0
  have hg : AnalyticAt ℝ (fun t => c * t) v := analyticAt_const.mul analyticAt_id
  rw [he.iteratedDeriv_eq, iteratedDeriv_fun_sub (poly_analytic _ _ _).contDiffAt hg.contDiffAt,
    poly_jet_top, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id, ite_eq_right (show k ≠ 0 by omega),
    ite_eq_right (show k ≠ 1 by omega), mul_zero, sub_zero]
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) hb

end Speissegger.Descent
