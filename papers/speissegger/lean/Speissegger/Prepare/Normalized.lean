module

public import Speissegger.Prepare.Tails

@[expose] public section

/-!
# Normalization of a family before Weierstrass preparation

The leading data are independent variables in the normalized family.
Every nonzero vector of data gives a nonzero limiting function.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Speissegger.Prepare.FiniteTaylor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E} {f : E × ℝ → ℝ} (T : FiniteTaylor a f)

abbrev Param := E × (Fin T.n → ℝ)

def kernel (w : T.Param × ℝ) : ℝ :=
  ∑ i : Fin T.n, w.1.2 i * (w.2^i.val + w.2^T.n * T.tail i (w.1.1,w.2))

theorem kernel_analytic (c : Fin T.n → ℝ) : AnalyticAt ℝ T.kernel ((a,c),0) := by
  unfold kernel
  apply Finset.analyticAt_fun_sum
  intro i _
  have hb := (ContinuousLinearMap.proj i : (Fin T.n → ℝ) →L[ℝ] ℝ).analyticAt c
  have h : AnalyticAt ℝ (fun w : T.Param × ℝ => w.1.2 i) ((a,c),0) :=
    hb.comp_of_eq (analyticAt_snd.comp analyticAt_fst) rfl
  have g : AnalyticAt ℝ (fun w : T.Param × ℝ => (w.1.1,w.2)) ((a,c),0) :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  exact h.mul ((analyticAt_snd.pow _).add ((analyticAt_snd.pow _).mul
    ((T.analytic i).comp_of_eq g rfl)))

theorem kernel_smul (u : E) (b t : ℝ) (c : Fin T.n → ℝ) :
    T.kernel ((u,b • c),t) = b * T.kernel ((u,c),t) := by
  simp [kernel,Finset.mul_sum,mul_assoc]

theorem kernel_order (c : Fin T.n → ℝ) (hc : c ≠ 0) :
    ¬ (fun t : ℝ => T.kernel ((a,c),t)) =ᶠ[𝓝 0] 0 := by
  classical
  let S := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : S.Nonempty := by
    by_contra h
    apply hc
    funext i
    by_contra hh
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
  let j := S.min' hs
  have hj : c j ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have hm (i : Fin T.n) (hi : c i ≠ 0) : j.val ≤ i.val :=
    S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  let g (t : ℝ) := ∑ i : Fin T.n, c i *
    (t^(i.val-j.val) + t^(T.n-j.val)*T.tail i (a,t))
  have hg : AnalyticAt ℝ g 0 := Finset.univ.analyticAt_fun_sum fun i _ =>
    analyticAt_const.mul ((analyticAt_id.pow _).add ((analyticAt_id.pow _).mul
      ((T.analytic i).comp (analyticAt_const.prod analyticAt_id))))
  have he (t : ℝ) : T.kernel ((a,c),t) = t^j.val * g t := by
    unfold kernel g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    have h₁ : t^j.val * t^(i.val-j.val) = t^i.val := by
      rw [← pow_add,Nat.add_sub_of_le (hm i hi)]
    have h₂ : t^j.val * t^(T.n-j.val) = t^T.n := by
      rw [← pow_add,Nat.add_sub_of_le j.isLt.le]
    dsimp only
    rw [← h₁, ← h₂]
    ring
  have hh : g 0 = c j := by
    have hn : T.n-j.val ≠ 0 := by omega
    unfold g
    rw [Finset.sum_eq_single j]
    · simp [hn]
    · intro i _ hi
      by_cases hh : c i = 0
      · simp [hh]
      have := hm i hh
      have hv : i.val-j.val ≠ 0 := by omega
      simp [hn,hv]
    · simp
  intro h
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), False := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (hg.continuousAt.eventually_ne (hh.symm ▸ hj)).filter_mono nhdsWithin_le_nhds]
      with t ht hp hne
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hp)) hne ((he t).symm.trans ht)
  exact hn.exists.choose_spec

end Speissegger.Prepare.FiniteTaylor
