module

public import PeriodCurveComparison.Meromorphic

@[expose] public section

/-!
# Meromorphic extension of definable punctured-disc solutions
-/

namespace SharpPeriods.ApparentMeromorphic

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Connectivity of the punctured complex disc
-/

section mDisc

open scoped Classical Topology
def disc (r : ℝ) : Set ℂ := Metric.ball 0 r ∩ {0}ᶜ

theorem open_disc (r : ℝ) : IsOpen (disc r) := Metric.isOpen_ball.inter isOpen_compl_singleton

theorem punctured {r : ℝ} (hr : 0 < r) : disc r ∈ 𝓝[≠] (0 : ℂ) :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)) self_mem_nhdsWithin

theorem connected (r : ℝ) : IsPreconnected (disc r) := by
  let V := ({0}ᶜ : Set ℂ) ×ˢ Ioo (0:ℝ) r
  let f := fun x : ℂ × ℝ => (x.2 / ‖x.1‖) • x.1
  have hc : IsPreconnected V := by
    apply IsPreconnected.prod _ isPreconnected_Ioo
    simpa [CurveComparison.line] using CurveComparison.connected {0}
  have cf : ContinuousOn f V :=
    (continuous_snd.continuousOn.div continuous_fst.norm.continuousOn (fun _ hx => norm_ne_zero_iff.mpr hx.1)).smul
      continuous_fst.continuousOn
  have he : f '' V = disc r := by
    ext z
    constructor
    · rintro ⟨⟨w,a⟩,⟨hw,ha⟩,rfl⟩
      have hz : ‖f (w,a)‖ = a := by
        change ‖(a / ‖w‖) • w‖ = a
        rw [norm_smul,Real.norm_of_nonneg (div_nonneg ha.1.le (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
      exact ⟨mem_ball_zero_iff.mpr (hz.trans_lt ha.2), norm_pos_iff.mp (ha.1.trans_eq hz.symm)⟩
    · intro hz
      exact ⟨(z,‖z‖),⟨hz.2,norm_pos_iff.mpr hz.2,mem_ball_zero_iff.mp hz.1⟩,
        by dsimp only [f]; rw [div_self (norm_ne_zero_iff.mpr hz.2),one_smul]⟩
  exact he ▸ hc.image f cf

end mDisc

/-!
## Meromorphic extension of definable punctured-disc solutions
-/

section mMer

open scoped Classical Topology
open CurveComparison (plane number plane_inj continuous_number plane_number finite_discrete)
open Boxes SharpLN.LN
variable {s : ℝ} {f : ℂ → ℂ}

def fiber (s : ℝ) (f : ℂ → ℂ) (c : ℂ) := {z | z ∈ disc s ∧ f z = c}
def Levels (s : ℝ) (f : ℂ → ℂ) := ∀ c, Converse.Def Leaves (number ⁻¹' fiber s f c)

theorem finite_level (h : Levels s f) (ha : AnalyticOnNhd ℂ f (disc s))
    (hc : ¬∃ w, ∀ z ∈ disc s, f z = w) (c : ℂ) : (fiber s f c).Finite := by
  have hd : IsDiscrete (fiber s f c) := by
    apply isDiscrete_iff_nhdsNE.mpr
    intro z hz
    rcases (ha z hz.1).eventually_eq_or_eventually_ne (analyticAt_const (v := c)) with he | he
    · exact (hc ⟨c,fun _ hx => ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (connected s) hz.1 he hx⟩).elim
    apply Filter.empty_mem_iff_bot.mp
    exact Filter.mem_inf_principal.mpr (he.mono fun _ hx h => hx h.2)
  exact Set.Finite.of_injOn (f := plane) (fun x hx => by simpa using hx) plane_inj.injOn
    (finite_discrete (h c) (hd.preimage continuous_number.continuousOn
      (LeftInverse.injective plane_number)))

theorem omission (ha : AnalyticOnNhd ℂ f (disc s)) (hf : ∀ c, (fiber s f c).Finite) (hr : 0 < s) :
    ∃ c : ℂ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), a ≤ ‖f z - c‖ := by
  let x := (0 : ℂ)
  rcases ha.is_constant_or_isOpen (connected s) with ⟨c,hc⟩ | ho
  · refine ⟨c+1,1,one_pos, (show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ disc s from punctured hr).mono fun z hz => ?_⟩
    simp [hc z hz]
  let V := fun n : ℕ => Metric.ball x (1 / (n + 1 : ℝ)) ∩ {x}ᶜ
  have hb : (𝓝[≠] x).HasBasis (fun _ : ℕ => True) V :=
    nhdsWithin_hasBasis Metric.nhds_basis_ball_inv_nat_succ _
  let U := fun n => f '' (V n ∩ disc s)
  have hu : ∀ n, IsOpen (U n) := fun n => ho _ inter_subset_right
    ((Metric.isOpen_ball.inter isOpen_compl_singleton).inter (open_disc s))
  have he : ¬∀ n, Dense (U n) := by
    intro h
    obtain ⟨c,hc⟩ := (dense_iInter_of_isOpen hu h).nonempty
    obtain ⟨n,_,hn⟩ := hb.mem_iff.mp (nhdsNE_le_cofinite x (hf c).compl_mem_cofinite)
    obtain ⟨z,⟨hz,ht⟩,eq⟩ := mem_iInter.mp hc n
    exact hn hz ⟨ht,eq⟩
  obtain ⟨n,hn⟩ := not_forall.mp he
  obtain ⟨c,hc⟩ := not_forall.mp hn
  obtain ⟨a,hp,hd⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hc)
  refine ⟨c,a,hp,?_⟩
  filter_upwards [hb.mem_of_mem (i := n) trivial, punctured hr] with z hz ht
  exact le_of_not_gt fun e => hd (show f z ∈ Metric.ball c a by simpa [dist_eq_norm] using e)
    (subset_closure ⟨z,⟨hz,ht⟩,rfl⟩)

theorem meromorphic (ha : AnalyticOnNhd ℂ f (disc s)) (hf : ∀ c, (fiber s f c).Finite) (hr : 0 < s) :
    MeromorphicAt f 0 := by
  let x := (0 : ℂ)
  change MeromorphicAt f x
  obtain ⟨c,a,hp,h⟩ := omission ha hf hr
  let g := fun z => (f z - c)⁻¹
  have hd : ∀ᶠ z in 𝓝[≠] x, DifferentiableAt ℂ g z := by
    filter_upwards [h, punctured hr] with z hz ht
    exact ((ha z ht).differentiableAt.sub_const c).inv (norm_pos_iff.mp (lt_of_lt_of_le hp hz))
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] x) (fun z => ‖g z - g x‖) := by
    refine ⟨a⁻¹ + ‖g x‖, h.mono fun z hz => (norm_sub_le _ _).trans ?_⟩
    exact add_le_add_left (by simpa [g] using (inv_le_inv₀ (lt_of_lt_of_le hp hz) hp).mpr hz) _
  let k := update g x ((𝓝[≠] x).limUnder g)
  have hc : ContinuousAt k x := continuousAt_update_same.mpr
    (Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb)
  have hk : AnalyticAt ℂ k x := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
    filter_upwards [hd, self_mem_nhdsWithin] with z hz ht
    exact hz.congr_of_eventuallyEq ((eventually_ne_nhds ht).mono fun t h => update_of_ne h _ _)
  apply (hk.meromorphicAt.inv.add (analyticAt_const (v := c)).meromorphicAt).congr
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [k,g,update_of_ne (show z ≠ x from hz)]

theorem extend (hr : 0 < s) (ha : AnalyticOnNhd ℂ f (disc s)) (h : Levels s f) : MeromorphicAt f 0 := by
  by_cases he : ∃ w, ∀ z ∈ disc s, f z = w
  · obtain ⟨w,hw⟩ := he
    apply (analyticAt_const (v := w)).meromorphicAt.congr
    filter_upwards [punctured hr] with z hz
    exact (hw z hz).symm
  exact meromorphic ha (finite_level h ha he) hr

end mMer

end
end SharpPeriods.ApparentMeromorphic
