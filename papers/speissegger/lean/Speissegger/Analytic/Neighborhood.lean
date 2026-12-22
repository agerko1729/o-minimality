module

public import Speissegger.Analytic.Graphs

@[expose] public section

/-!
# Analytic transitions near a continuous oriented path

The path may pass through singularities. Its endpoints must be
regular. All the blocks, including the frontiers needed in the
crossing argument, fit inside the open chart.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin
namespace Speissegger.Analytic
open Itinerary Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {a : A} {γ : ℝ → Plane}

theorem path_radius (hc : ContinuousOn γ (Icc 0 1))
    (hin : MapsTo γ (Icc 0 1) (Metric.ball 0 1)) :
    ∃ s > (0:ℝ), ∀ q ∈ Icc 0 1, ∀ z, dist z (γ q) < s → z ∈ Metric.ball 0 1 := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.norm
  have h := mem_ball_zero_iff.mp (hin hu)
  refine ⟨1-‖γ u‖,sub_pos.mpr h,fun t ht z hz => mem_ball_zero_iff.mpr ?_⟩
  have ht' : ‖γ t‖ ≤ ‖γ u‖ := hm ht
  have hd := dist_triangle z (γ t) 0
  simp only [dist_zero_right] at hd
  linarith

theorem balls_meet {δ s t : ℝ} {cs : List Plane} (h : InBalls γ δ cs s t) :
    ∀ c ∈ cs, ∃ u ∈ Icc s t, dist (γ u) c < δ := by
  induction cs generalizing s with
  | nil => simp
  | cons p cs ih =>
    obtain ⟨r,hr,hp,h⟩ := h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨s,⟨le_rfl,hr.le.trans h.le⟩,hp (left_mem_Icc.mpr hr.le)⟩
    obtain ⟨q,hq,hz⟩ := ih h c hc
    exact ⟨q,⟨hr.le.trans hq.1,hq.2⟩,hz⟩

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem balls_boxed {δ s : ℝ} {cs : List Plane}
    (hs : ∀ q ∈ Icc 0 1, ∀ z, dist z (γ q) < s → z ∈ Metric.ball 0 1)
    (h : InBalls γ δ cs 0 1) (hδ : δ+(δ+δ) ≤ s) :
    ∀ b ∈ ballWord (A := A) (δ+δ) cs, Boxed B b := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨u,hu,hd⟩ := balls_meet h c hc
  have hm : closure (Metric.ball c (δ+δ)) ⊆ Metric.ball 0 1 := by
    intro z hz
    have hh := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz)
    rw [dist_comm] at hd
    exact hs u hu z (by linarith [dist_triangle z c (γ u)])
  have hk : Metric.ball c (δ+δ) ⊆ Metric.ball 0 1 := subset_closure.trans hm
  exact ⟨fun _ _ => hk,fun _ _ => hk,fun _ _ => hk,fun _ _ => hm⟩

theorem localized_box (hh : CompactCoverage B) (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) (hab : B ∈ 𝓝 a)
    (hc : ContinuousOn γ (Icc 0 1)) (hin : MapsTo γ (Icc 0 1) (Metric.ball 0 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Localized V a γ := by
  have hcont (q) (hq : q ∈ Icc 0 1) : ContinuousAt V (a,γ q) :=
    (ha _ ⟨mem_of_mem_nhds hab,Metric.ball_subset_closedBall (hin hq)⟩).continuousAt
  intro ε hε
  obtain ⟨F,hf,hF,ρ,hρ,hs⟩ := endpoint_neighborhood (L := sourceAtoms)
    (hcont _ (left_mem_Icc.mpr zero_le_one)) (hcont _ (right_mem_Icc.mpr zero_le_one)) hx hy
  let E := F ∩ Prod.fst ⁻¹' B
  have he : E ∈ 𝓝 (a,γ 0,γ 1) := inter_mem hf (continuous_fst.continuousAt hab)
  have hE : Definable sourceAtoms E := hF.inter (DefMap.var.fst.test hb)
  obtain ⟨μ,hμ,hsub⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨s,hs₀,hsq⟩ := path_radius hc hin
  let δ := min (min ε s) (min ρ μ) / 4
  have hδ : 0 < δ := div_pos (lt_min (lt_min hε hs₀) (lt_min hρ hμ)) (by norm_num)
  have hδ₁ : δ+(δ+δ) ≤ min ε s := by
    have hh : 4*δ ≤ min ε s := by dsimp [δ]; linarith [min_le_left (min ε s) (min ρ μ)]
    linarith
  have hδ₂ : 4*δ ≤ min ρ μ := by dsimp [δ]; linarith [min_le_right (min ε s) (min ρ μ)]
  have hδρ : δ+δ ≤ ρ := by linarith [min_le_left ρ μ]
  have hδμ : δ ≤ μ := by linarith [min_le_right ρ μ]
  obtain ⟨cs,hcs⟩ := balls_cover hc zero_lt_one hδ
  let bs := ballWord (A := A) (δ+δ) cs
  have hn : bs ≠ [] := by simpa [bs,ballWord] using hcs.ne_nil zero_lt_one
  have hd : ∀ b ∈ bs, b.Named sourceAtoms ∧ Suitable V E b := by
    intro b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨ballBlock_named _ _,fun a x y h => hs _ (add_pos hδ hδ) hδρ c a x y h.1⟩
  have hbox := balls_boxed (B := B) hsq hcs (hδ₁.trans (min_le_right _ _))
  obtain ⟨hdepth,hgraph,hfirst⟩ := itinerary hh hB hb ha hE inter_subset_right
    (fun b hb => ⟨(hd b hb).1,hbox b hb,(hd b hb).2⟩) hn
  refine ⟨δ,hδ,E,he,cs,hn,hE,hd,hdepth,hgraph,hfirst,fun a' T η => ⟨?_,?_⟩⟩
  · intro ha hnear
    have htrack := (inBalls_tracks a').mp (hcs.near hnear)
    refine ⟨hsub ?_,htrack⟩
    obtain ⟨f,_,_,hf₀,hf₁,hdist⟩ := hnear
    have hleft := hdist 0 (left_mem_Icc.mpr zero_le_one)
    have hright := hdist 1 (right_mem_Icc.mpr zero_le_one)
    rw [hf₀] at hleft
    rw [hf₁] at hright
    change max (dist a' a) (max (dist (η 0) (γ 0)) (dist (η T) (γ 1))) < μ
    exact (max_lt ha (max_lt hleft hright)).trans_le hδμ
  intro ht
  exact hcs.matching ((inBalls_tracks a').mpr ht) (hcs.ne_nil zero_lt_one) (hδ₁.trans (min_le_left _ _))

theorem compact_chart (ha : ∀ p ∈ Metric.closedBall (0 : Plane) 1, AnalyticAt ℝ V (a,p)) :
    ∃ B ∈ 𝓝 a, IsCompact B ∧ Definable sourceAtoms B ∧
      AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1) := by
  have ht : ∀ᶠ p in 𝓝 a, ∀ z ∈ Metric.closedBall (0 : Plane) 1, AnalyticAt ℝ V (p,z) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    exact fun z hz => (ha z hz).eventually_analyticAt
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨E,he,hE,hs⟩ := named_neighborhood (L := sourceAtoms) (Metric.ball_mem_nhds a (half_pos hr))
  have h₀ : closure E ⊆ Metric.closedBall a (r/2) :=
    closure_minimal (hs.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  refine ⟨closure E,mem_of_superset he subset_closure,
    (isCompact_closedBall ..).of_isClosed_subset isClosed_closure h₀,hE.closure,?_⟩
  exact fun p hp => hsub (Metric.closedBall_subset_ball (half_lt_self hr) (h₀ hp.1)) _ hp.2

end Speissegger.Analytic
