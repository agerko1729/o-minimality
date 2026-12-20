module

public import PeriodRelativeBettiDisc.Perturb

@[expose] public section

/-!
# A joint analytic deformation lifting an entire disc of perturbations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function Matrix
open scoped Topology
variable {m : ℕ} (p : Fin m → Poly m) (a : ℂ → Vec m)

private theorem uniformly {h : ℂ × Vec m → Prop} (hh : ∀ᶠ x in 𝓝 0, h x)
    {b : ℂ → Vec m} (hb : ContinuousAt b 0) (hz : b 0 = 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ t : ℂ, ‖t‖ ≤ 1 → h (z,t • b z) := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp hh
  have h' : ∀ᶠ z in 𝓝 (0:ℂ), ‖b z‖ < δ :=
    hb.norm.eventually (eventually_lt_nhds (by simpa [hz] using hδ))
  filter_upwards [h',Metric.ball_mem_nhds 0 hδ] with z hz' he' t ht
  apply he
  rw [dist_zero_right,Prod.norm_def,max_lt_iff]
  refine ⟨by simpa [Metric.mem_ball] using he',?_⟩
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hz'

theorem motion (h : MerVec a) (hi : ∀ᶠ z in 𝓝[≠] (0:ℂ), IsUnit (AlgebraicChart.matrix p (a z))) :
    ∃ k : ℕ, ∀ b : ℂ → Vec m, AnalyticAt ℂ b 0 → b 0 = 0 →
    ∃ x : ℂ × ℂ → Vec m, (∀ t, MerVec (fun z => x (z,t))) ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      x (z,0) = a z ∧ ∀ t : ℂ, ‖t‖ ≤ 1 → AnalyticAt ℂ x (z,t) ∧
        AlgebraicChart.evaluate p (x (z,t)) = AlgebraicChart.evaluate p (a z) + z^k • (t • b z) := by
  obtain ⟨k,u,hu,_,h₀,he⟩ := perturb p a h hi
  refine ⟨k,fun b hb hb₀ => ?_⟩
  let v : ℂ × ℂ → ℂ × Vec m := fun x => (x.1,x.2 • b x.1)
  let y : ℂ × ℂ → Vec m := fun x => u (v x)
  let w : ℂ × ℂ → Vec m := fun x => step p a k x.1 (y x)
  have hy (z t : ℂ) (ht : AnalyticAt ℂ b z) (ht' : AnalyticAt ℂ u (v (z,t))) :
      AnalyticAt ℂ y (z,t) := ht'.comp (analyticAt_fst.prod (analyticAt_snd.smul
        (ht.comp (f := Prod.fst) (x := (z,t)) analyticAt_fst)))
  have hm := mer_inverse p a h
  refine ⟨w,?_,?_⟩
  · intro t i
    have hu' : AnalyticAt ℂ u (v (0,t)) := by rw [show v (0,t) = 0 by simp [v,hb₀]]; exact hu
    have hh : AnalyticAt ℂ (fun z => y (z,t)) 0 :=
      (hy 0 t hb hu').comp (f := fun z => (z,t)) (analyticAt_id.prod analyticAt_const)
    refine (h i).fun_add ((analyticAt_id.fun_pow k).meromorphicAt.fun_mul ?_)
    exact MeromorphicAt.fun_sum (s := Finset.univ) fun j _ =>
      (hm i j).fun_mul (analyticAt_pi_iff.mp hh j).meromorphicAt
  have h₁ := uniformly (he.and hu.eventually_analyticAt) hb.continuousAt hb₀
  have h₂ := eventually_all.mpr (fun i => (h i).eventually_analyticAt)
  have h₃ := eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hm i j).eventually_analyticAt))
  filter_upwards [self_mem_nhdsWithin,(h₀.and (h₁.and hb.eventually_analyticAt)).filter_mono nhdsWithin_le_nhds,
    h₂,h₃] with z hz hh hA hM
  refine ⟨by simp [w,y,v,hh.1,step],fun t ht => ?_⟩
  obtain ⟨hE,hU⟩ := hh.2.1 t ht
  refine ⟨?_,hE hz⟩
  have hY := hy z t hh.2.2 hU
  apply analyticAt_pi_iff.mpr
  intro i
  have hF : AnalyticAt ℂ (fun x : ℂ × ℂ => a x.1 i) (z,t) :=
    (hA i).comp (f := Prod.fst) (x := (z,t)) analyticAt_fst
  refine hF.fun_add ((analyticAt_fst.fun_pow k).fun_mul ?_)
  change AnalyticAt ℂ (fun x : ℂ × ℂ => ∑ j, inverse p a x.1 i j * y x j) (z,t)
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
  exact ((hM i j).comp (f := Prod.fst) (x := (z,t)) analyticAt_fst).fun_mul
    (analyticAt_pi_iff.mp hY j)

end SharpPeriods.RelativeBetti.DiscMonodromy
