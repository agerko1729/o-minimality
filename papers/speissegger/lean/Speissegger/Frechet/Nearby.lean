module

public import Speissegger.Frechet.Patches
public import Speissegger.Analytic.Neighborhood

@[expose] public section

/-!
# Joint analyticity near the reference path

The ambient field is arbitrary away from this path. Compactness
supplies a uniform radius of joint analyticity and a compact
definable parameter neighborhood.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Itinerary

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {V : A × Plane → Plane} {a : A} {γ : ℝ → Plane}

theorem tube {K : Set Plane} (hc : IsCompact K) (hv : ∀ x ∈ K, AnalyticAt ℝ V (a,x)) :
    ∃ B ∈ 𝓝 a, IsCompact B ∧ Definable sourceAtoms B ∧ ∃ r > (0:ℝ),
      ∀ u ∈ B, ∀ x ∈ K, ∀ y, dist y x < r → AnalyticAt ℝ V (u,y) := by
  have h : ∀ᶠ w : A × Plane in 𝓝 (a,0), ∀ x ∈ K, AnalyticAt ℝ V (w.1,w.2+x) := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    have ht : Continuous (fun z : (A × Plane) × Plane => (z.1.1,z.1.2+z.2)) := by fun_prop
    have hm := ht.tendsto ((a,0),x)
    simp only [zero_add] at hm
    exact hm.eventually (hv x hx).eventually_analyticAt
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨E,he,hE,hs⟩ := named_neighborhood (L := sourceAtoms) (Metric.ball_mem_nhds a (half_pos hr))
  have h₀ : closure E ⊆ Metric.closedBall a (r/2) :=
    closure_minimal (hs.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  refine ⟨closure E,mem_of_superset he subset_closure,
    (isCompact_closedBall ..).of_isClosed_subset isClosed_closure h₀,hE.closure,r,hr,?_⟩
  intro u hu x hx y hy
  have hw : (u,y-x) ∈ Metric.ball (a,0) r := by
    change max (dist u a) (dist (y-x) 0) < r
    rw [dist_zero_right,← dist_eq_norm]
    exact max_lt (Metric.closedBall_subset_ball (half_lt_self hr) (h₀ hu)) hy
  simpa only [sub_add_cancel] using hsub hw x hx

/-- The geometric construction needs only continuity of the reference
path. Every block may have its own analytic phase chart. -/
theorem local_blocks (hc : ContinuousOn γ I) (hv : ∀ t ∈ I, AnalyticAt ℝ V (a,γ t))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ∈ 𝓝 a, Definable sourceAtoms B ∧ ∃ δ > (0:ℝ), ∃ E ∈ 𝓝 (a,γ 0,γ 1), ∃ cs : List Plane,
      let bs := ballWord (A := A) (δ+δ) cs
      bs ≠ [] ∧ Definable sourceAtoms E ∧ E ⊆ Prod.fst ⁻¹' B ∧
      (∀ b ∈ bs, Charted V B b ∧ Suitable V E b) ∧ (∃ n, ∀ b ∈ bs, SplitDepth V E b n) ∧
      ∀ (a' : A) (T : ℝ) (η : ℝ → Plane),
        (dist a' a < δ → Itinerary.Near γ η 0 1 0 T δ → (a',η 0,η T) ∈ E ∧ Tracks a' η bs 0 T) ∧
        (Tracks a' η bs 0 T → Itinerary.Near γ η 0 1 0 T ε) := by
  obtain ⟨B,hab,hB,hb,r,hr,ha⟩ := tube (isCompact_Icc.image_of_continuousOn hc) (by
    rintro _ ⟨t,ht,rfl⟩
    exact hv t ht)
  obtain ⟨G,hg,hG,ρ,hρ,hs⟩ := endpoint_neighborhood (L := sourceAtoms)
    (hv _ (left_mem_Icc.mpr zero_le_one)).continuousAt
    (hv _ (right_mem_Icc.mpr zero_le_one)).continuousAt hx hy
  let E := G ∩ Prod.fst ⁻¹' B
  have he : E ∈ 𝓝 (a,γ 0,γ 1) := inter_mem hg (continuous_fst.continuousAt hab)
  have hE : Definable sourceAtoms E := hG.inter (DefMap.var.fst.test hb)
  obtain ⟨μ,hμ,hsub⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (min ε r) (min ρ μ) / 8
  have hδ : 0 < δ := div_pos (lt_min (lt_min hε hr) (lt_min hρ hμ)) (by norm_num)
  have hδ₁ : 8*δ ≤ min ε r := by dsimp [δ]; linarith [min_le_left (min ε r) (min ρ μ)]
  have hδ₂ : 8*δ ≤ min ρ μ := by dsimp [δ]; linarith [min_le_right (min ε r) (min ρ μ)]
  have hδε : δ+(δ+δ) ≤ ε := by linarith [min_le_left ε r]
  have hδr : 5*δ < r := by linarith [min_le_right ε r]
  have hδρ : δ+δ ≤ ρ := by linarith [min_le_left ρ μ]
  have hδμ : δ ≤ μ := by linarith [min_le_right ρ μ]
  obtain ⟨cs,hcs⟩ := balls_cover hc zero_lt_one hδ
  let bs := ballWord (A := A) (δ+δ) cs
  have hn : bs ≠ [] := by simpa [bs,ballWord] using hcs.ne_nil zero_lt_one
  have hd : ∀ b ∈ bs, (Charted V B b ∧ Suitable V E b) ∧ ∃ n, SplitDepth V E b n := by
    intro b hmem
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hmem
    obtain ⟨q,hq,hdist⟩ := Analytic.balls_meet hcs c hm
    let F : Frame := ⟨c,4*δ,by linarith⟩
    have hsmall : δ+δ < F.radius := by change δ+δ < 4*δ; linarith
    have hv : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall F.center F.radius) := by
      rintro ⟨u,z⟩ ⟨hu,hz⟩
      change dist z c ≤ 4*δ at hz
      exact ha u hu (γ q) (mem_image_of_mem _ hq) z
        (by linarith [dist_triangle z c (γ q),dist_comm c (γ q)])
    have hsu : Suitable V E (ballBlock (δ+δ) c) :=
      fun a x y h => hs _ (add_pos hδ hδ) hδρ c a x y h.1
    exact ⟨⟨F.charted hB hb hv hsmall.le,hsu⟩,
      F.depth hB hb hv inter_subset_right (add_pos hδ hδ) hsmall hsu⟩
  refine ⟨B,hab,hb,δ,hδ,E,he,cs,hn,hE,inter_subset_right,fun b hm => (hd b hm).1,
    split_list (fun b hm => (hd b hm).2),fun a' T η => ⟨?_,?_⟩⟩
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
  exact hcs.matching ((inBalls_tracks a').mpr ht) (hcs.ne_nil zero_lt_one) hδε

end Speissegger.Frechet
