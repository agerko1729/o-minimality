module

public import Speissegger.COne.SphereItinerary
public import Speissegger.Recovery.SphereNeighborhood

@[expose] public section

/-!
# Localization within one-sided parameter families

At regular endpoints continuity need only hold along
the given parameter set and the sphere. No condition
on the field along the interior reference path is needed.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin Speissegger.Sphere Speissegger.Sphere.Itinerary

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {B : Set A} {a : A} {x y : Space} {L : Set Atom}

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem endpoint_chart (hv : ContinuousWithinAt V (B ×ˢ globe) (a,x)) (ht : Tangent (fun z => V (a,z)))
    (hg : x ∈ globe) (hx : V (a,x) ≠ 0) :
    ∃ n ∈ globe, ∃ (i : Bool) (r : ℝ), 0 < r ∧ ∀ a' z, a' ∈ B → z ∈ globe →
      dist a' a < r → dist z x < r →
      z ∈ visible n ∧ Geometry.axis i (chartField n (fun p => V (a',p)) (read n z)) ≠ 0 := by
  obtain ⟨n,hn,hxv⟩ := exists_visible hg
  let F := fun w : A × Space => velocity (read n w.2) (reflect n (V w))
  have he (m : A) (z : Space) (hz : z ∈ visible n) :
      chartField n (fun p => V (m,p)) (read n z) = F (m,z) := by
    rw [chartField,paint_read hn hz]
  have hF : ContinuousWithinAt F (B ×ˢ globe) (a,x) := by
    let f := fun w : Plane × Space => velocity w.1 w.2
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun _ =>
      (analytic_velocity analyticAt_fst analyticAt_snd).continuousAt
    have hd : Continuous (reflect n) := continuous_iff_continuousAt.mpr fun _ =>
      (analytic_reflect analyticAt_const analyticAt_id).continuousAt
    have hr : ContinuousAt (fun w : A × Space => read n w.2) (a,x) :=
      (read_continuousAt hn hxv).comp_of_eq continuousAt_snd rfl
    let g := fun w : A × Space => (read n w.2,reflect n (V w))
    have hcomp : ContinuousWithinAt (reflect n ∘ V) (B ×ˢ globe) (a,x) :=
      hd.continuousAt.comp_continuousWithinAt hv
    have hp : ContinuousWithinAt g (B ×ˢ globe) (a,x) := hr.continuousWithinAt.prodMk hcomp
    change ContinuousWithinAt (f ∘ g) (B ×ˢ globe) (a,x)
    exact hc.continuousAt.comp_continuousWithinAt hp
  have hne : F (a,x) ≠ 0 := by
    rw [← he _ _ hxv,chart_regular ht hn,paint_read hn hxv]
    exact hx
  have hi : ∃ i : Bool, Geometry.axis i (F (a,x)) ≠ 0 := by
    by_cases h : (F (a,x)).1 = 0
    · exact ⟨false,fun k => hne (Prod.ext h k)⟩
    exact ⟨true,h⟩
  obtain ⟨i,hi⟩ := hi
  have h : ∀ᶠ w in 𝓝 (a,x), w ∈ B ×ˢ globe → Geometry.axis i (F w) ≠ 0 := by
    apply eventually_nhdsWithin_iff.mp
    exact ((Geometry.axis i).continuous.continuousAt.comp_continuousWithinAt hF).tendsto.eventually
      (eventually_ne_nhds hi)
  have hmiss : ∀ᶠ w : A × Space in 𝓝 (a,x), w.2 ≠ pole n :=
    continuousAt_snd.eventually_ne hxv.2
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hmiss.and h)
  refine ⟨n,hn,i,r,hr,fun a' z hab hz ha hz' => ?_⟩
  obtain ⟨hne,hi'⟩ := hr' (show (a',z) ∈ Metric.ball (a,x) r from max_lt ha hz')
  have hv' : z ∈ visible n := ⟨hz,hne⟩
  exact ⟨hv',by rw [he _ _ hv']; exact hi' ⟨hab,hz⟩⟩

theorem endpoint_neighborhood (hxv : ContinuousWithinAt V (B ×ˢ globe) (a,x)) (hyv : ContinuousWithinAt V (B ×ˢ globe) (a,y))
    (ht : Tangent (fun z => V (a,z))) (hxg : x ∈ globe) (hyg : y ∈ globe)
    (hx : V (a,x) ≠ 0) (hy : V (a,y) ≠ 0) :
    ∃ E ∈ 𝓝 (a,x,y), Definable L E ∧ ∃ τ > (0:ℝ), ∃ D : Space → Set Space,
      ∀ r, 0 < r → r ≤ τ → ∀ c, (ballBlock (A := A) D r c).Named L ∧
        Suitable V (E ∩ {w : A × Pair | w.1 ∈ B}) (ballBlock D r c) := by
  obtain ⟨n,hn,i,r₀,hr₀,h₀⟩ := endpoint_chart hxv ht hxg hx
  obtain ⟨m,hm,j,r₁,hr₁,h₁⟩ := endpoint_chart hyv ht hyg hy
  let ρ := min r₀ r₁ / 4
  have hρ : 0 < ρ := div_pos (lt_min hr₀ hr₁) (by norm_num)
  have hρ₀ : 4*ρ ≤ r₀ := by dsimp [ρ]; linarith [min_le_left r₀ r₁]
  have hρ₁ : 4*ρ ≤ r₁ := by dsimp [ρ]; linarith [min_le_right r₀ r₁]
  obtain ⟨E,he,hE,hsub⟩ := Speissegger.Itinerary.named_neighborhood (L := L) (Metric.ball_mem_nhds (a,x,y) hρ)
  obtain ⟨τ,hτ,hτρ,hbasis⟩ := uniform_basis (L := L) hρ
  choose D hD using hbasis
  refine ⟨E,he,hE,τ,hτ,D,fun r _ hr c => ⟨ballBlock_named (hD c).known _,?_⟩⟩
  intro a' x' y' he'
  have hd := hsub he'.1
  change max (dist a' a) (max (dist x' x) (dist y' y)) < ρ at hd
  simp only [max_lt_iff] at hd
  have bound (z u v : Space) (hz : (a',z) ∈ (ballBlock D r c).inlet ∪
      (ballBlock D r c).inside ∪ (ballBlock D r c).outlet)
      (hu : u ∈ D c) (hv : dist u v < ρ) : dist z v < 3*ρ := by
    have hzc : dist z c < r := by rcases hz with (h | h) | h <;> exact h
    have hcu : dist c u < ρ := by rw [dist_comm]; exact (hD c).outer hu
    linarith [dist_triangle z c u,dist_triangle z u v]
  by_cases hxin : x' ∈ D c
  · exact .inl ⟨n,hn,i,fun z hg hz => h₀ _ _ he'.2 hg (by linarith [hd.1])
      (by linarith [bound z x' x hz hxin hd.2.1])⟩
  by_cases hyin : y' ∈ D c
  · exact .inl ⟨m,hm,j,fun z hg hz => h₁ _ _ he'.2 hg (by linarith [hd.1])
      (by linarith [bound z y' y hz hyin hd.2.2])⟩
  exact .inr ⟨(hD c).openRel,(hD c).borderConn,hxin,hyin,
    fun _ hz => (hD c).inner ⟨Metric.ball_subset_ball hr hz.1,hz.2⟩⟩

theorem ProjectedData.localized {γ : ℝ → Space} (hV : ProjectedData V)
    (hb : Definable sourceAtoms B)
    (h₀ : ContinuousWithinAt V (B ×ˢ globe) (a,γ 0))
    (h₁ : ContinuousWithinAt V (B ×ˢ globe) (a,γ 1))
    (hγ : ContinuousOn γ (Icc 0 1)) (hxg : γ 0 ∈ globe) (hyg : γ 1 ∈ globe)
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Localized B V a γ := by
  intro ε hε
  obtain ⟨F,hf,hF,ρ,hρ,D,hs⟩ := endpoint_neighborhood (L := sourceAtoms)
    h₀ h₁ (hV.tangent a) hxg hyg hx hy
  let E := F ∩ {w : A × Pair | w.1 ∈ B}
  have hE : Definable sourceAtoms E := hF.inter (DefMap.var.fst.test hb)
  have he : E ∈ 𝓝[{w : A × Pair | w.1 ∈ B}] (a,γ 0,γ 1) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds hf) self_mem_nhdsWithin
  have hpar : ∀ w ∈ E, w.1 ∈ B := fun _ h => h.2
  obtain ⟨μ,hμ,hsub⟩ := Metric.mem_nhds_iff.mp hf
  let δ := min ε (min ρ μ) / 4
  have hδ : 0 < δ := div_pos (lt_min hε (lt_min hρ hμ)) (by norm_num)
  have hδ₁ : δ+(δ+δ) ≤ ε := by
    have hh : 4*δ ≤ ε := by dsimp [δ]; linarith [min_le_left ε (min ρ μ)]
    linarith
  have hδ₂ : 4*δ ≤ min ρ μ := by dsimp [δ]; linarith [min_le_right ε (min ρ μ)]
  have hδρ : δ+δ ≤ ρ := by linarith [min_le_left ρ μ]
  have hδμ : δ ≤ μ := by linarith [min_le_right ρ μ]
  obtain ⟨cs,hcs⟩ := balls_cover hγ zero_lt_one hδ
  let bs := ballWord (A := A) D (δ+δ) cs
  have hn : bs ≠ [] := by simpa [bs,ballWord] using hcs.ne_nil zero_lt_one
  have hd : ∀ b ∈ bs, b.Named sourceAtoms ∧ Suitable V E b := by
    intro b hb'
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb'
    obtain ⟨hn,hs⟩ := hs _ (add_pos hδ hδ) hδρ c
    exact ⟨hn,hs⟩
  have hname := fun b hb => (hd b hb).1
  have hsuit := fun b hb => (hd b hb).2
  obtain ⟨hdepth,hgraph,hfirst⟩ := hV.itinerary hE hname hsuit hn
  refine ⟨δ,hδ,E,he,D,cs,hn,hE,hpar,hd,hdepth,hgraph,hfirst,fun a' T η => ⟨?_,?_⟩⟩
  · intro ha' hdist hnear
    have htrack := (inBalls_tracks a' D).mp (hcs.near hnear)
    refine ⟨⟨hsub ?_,ha'⟩,htrack⟩
    obtain ⟨f,_,_,hf₀,hf₁,hnear'⟩ := hnear
    have hleft := hnear' 0 (left_mem_Icc.mpr zero_le_one)
    have hright := hnear' 1 (right_mem_Icc.mpr zero_le_one)
    rw [hf₀] at hleft
    rw [hf₁] at hright
    change max (dist a' a) (max (dist (η 0) (γ 0)) (dist (η T) (γ 1))) < μ
    exact (max_lt hdist (max_lt hleft hright)).trans_le hδμ
  intro ht'
  exact hcs.matching ((inBalls_tracks a' D).mpr ht') (hcs.ne_nil zero_lt_one) hδ₁

end Speissegger.COne.Spherical
