module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Finite time at a regular endpoint

If an integral curve has a limit as time tends to either infinity, the
vector field must vanish there. A supporting functional turns a nonzero
limiting velocity into a positive scalar limiting derivative.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Endpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {γ : ℝ → E} {x y : E}


private lemma velocity_limit {l : Filter ℝ}
    (hl : ∀ s ∈ l, ∃ a : ℝ, Icc a (a+1) ⊆ s)
    (hd : ∀ᶠ t in l, HasDerivAt γ (X (γ t)) t)
    (hc : ContinuousAt X x) (ht : Tendsto γ l (𝓝 x)) : X x = 0 := by
  by_contra hn
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℝ (X x) (norm_ne_zero_iff.mpr hn)
  let ε := g (X x) / 4
  have hp : 0 < ε := by dsimp [ε]; rw [hg]; positivity
  have he : 2*ε < g (X x) := by unfold ε at hp ⊢; linarith
  let f := g ∘ γ
  let v := fun t => g (X (γ t))
  have hf : Tendsto f l (𝓝 (g x)) := g.continuous.continuousAt.tendsto.comp ht
  have hv : Tendsto v l (𝓝 (g (X x))) := g.continuous.continuousAt.tendsto.comp (hc.tendsto.comp ht)
  have hh : ∀ᶠ t in l, HasDerivAt f (v t) t ∧ 2*ε < v t ∧ g x - ε < f t ∧ f t < g x + ε := by
    filter_upwards [hd,hv.eventually_const_lt he,hf.eventually_const_lt (sub_lt_self _ hp),
      hf.eventually_lt_const (lt_add_of_pos_right _ hp)] with t hd hv h₀ h₁
    exact ⟨g.hasFDerivAt.comp_hasDerivAt t hd,hv,h₀,h₁⟩
  obtain ⟨a,ha⟩ := hl _ hh
  obtain ⟨b,hb,hv'⟩ := exists_hasDerivAt_eq_slope f v (lt_add_one a)
    (fun _ hu => (ha hu).1.continuousAt.continuousWithinAt)
    (fun _ hu => (ha (Ioo_subset_Icc_self hu)).1)
  have hv := (ha (Ioo_subset_Icc_self hb)).2.1
  have hf₀ := (ha (left_mem_Icc.mpr (lt_add_one a).le)).2.2.1
  have hf₁ := (ha (right_mem_Icc.mpr (lt_add_one a).le)).2.2.2
  rw [show a+1-a=1 by ring,div_one] at hv'
  linarith

theorem at_top (hd : ∀ᶠ t in atTop, HasDerivAt γ (X (γ t)) t)
    (hc : ContinuousAt X x) (ht : Tendsto γ atTop (𝓝 x)) : X x = 0 := by
  refine velocity_limit ?_ hd hc ht
  intro s hs
  obtain ⟨b,hb⟩ := eventually_atTop.1 hs
  exact ⟨b,fun z hz => hb z hz.1⟩

theorem at_bot (hd : ∀ᶠ t in atBot, HasDerivAt γ (X (γ t)) t)
    (hc : ContinuousAt X x) (ht : Tendsto γ atBot (𝓝 x)) : X x = 0 := by
  refine velocity_limit ?_ hd hc ht
  intro s hs
  obtain ⟨b,hb⟩ := eventually_atBot.1 hs
  exact ⟨b-1,fun z hz => hb z (by linarith [hz.2])⟩

end Speissegger.Endpoint
