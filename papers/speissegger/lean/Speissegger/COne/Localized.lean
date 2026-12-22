module

public import Speissegger.COne.Itinerary

@[expose] public section

/-! # Local passages within a prescribed planar parameter family -/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns Speissegger.Itinerary

namespace Speissegger.COne.Planar

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {B : Set A} {a : A} {x y : Plane} {L : Set Atom}

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem endpoint_chart (hv : ContinuousWithinAt V (Prod.fst ⁻¹' B) (a,x)) (hx : V (a,x) ≠ 0) :
    ∃ (i : Bool) (r : ℝ), 0 < r ∧ ∀ a' z, a' ∈ B → dist a' a < r → dist z x < r →
      Geometry.axis i (V (a',z)) ≠ 0 := by
  have hi : ∃ i : Bool, Geometry.axis i (V (a,x)) ≠ 0 := by
    by_cases h : (V (a,x)).1 = 0
    · exact ⟨false,fun k => hx (Prod.ext h k)⟩
    exact ⟨true,h⟩
  obtain ⟨i,hi⟩ := hi
  have h : ∀ᶠ w in 𝓝 (a,x), w ∈ Prod.fst ⁻¹' B → Geometry.axis i (V w) ≠ 0 := by
    apply eventually_nhdsWithin_iff.mp
    exact ((Geometry.axis i).continuous.continuousAt.comp_continuousWithinAt hv).tendsto.eventually
      (eventually_ne_nhds hi)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨i,r,hr,fun a' z hb ha hz => hr' (show (a',z) ∈ Metric.ball (a,x) r from max_lt ha hz) hb⟩

/-- The radius is uniform for every centre in the entire plane. -/
theorem endpoint_neighborhood (hxv : ContinuousWithinAt V (Prod.fst ⁻¹' B) (a,x)) (hyv : ContinuousWithinAt V (Prod.fst ⁻¹' B) (a,y))
    (hx : V (a,x) ≠ 0) (hy : V (a,y) ≠ 0) :
    ∃ E ∈ 𝓝 (a,x,y), Definable L E ∧ ∃ ρ > (0:ℝ),
      ∀ r, 0 < r → r ≤ ρ → ∀ c, Suitable V (E ∩ Prod.fst ⁻¹' B) (ballBlock r c) := by
  obtain ⟨i,r₀,hr₀,h₀⟩ := endpoint_chart hxv hx
  obtain ⟨j,r₁,hr₁,h₁⟩ := endpoint_chart hyv hy
  let ρ := min r₀ r₁ / 4
  have hρ : 0 < ρ := div_pos (lt_min hr₀ hr₁) (by norm_num)
  have hρ₀ : 4*ρ ≤ r₀ := by dsimp [ρ]; linarith [min_le_left r₀ r₁]
  have hρ₁ : 4*ρ ≤ r₁ := by dsimp [ρ]; linarith [min_le_right r₀ r₁]
  obtain ⟨E,he,hE,hsub⟩ := named_neighborhood (L := L) (Metric.ball_mem_nhds (a,x,y) hρ)
  refine ⟨E,he,hE,ρ,hρ,fun r hr hr' c a' x' y' he' => ?_⟩
  have hd := hsub he'.1
  change max (dist a' a) (max (dist x' x) (dist y' y)) < ρ at hd
  simp only [max_lt_iff] at hd
  have bound (z u v : Plane) (hz : (a',z) ∈ (ballBlock r c).inlet ∪
      (ballBlock r c).inside ∪ (ballBlock r c).outlet)
      (hu : u ∈ Metric.ball c r) (hv : dist u v < ρ) : dist z v < 3*ρ := by
    have hzc : dist z c < r := by rcases hz with (h | h) | h <;> exact h
    have hcu : dist c u < r := by rw [dist_comm]; exact hu
    linarith [dist_triangle z c u,dist_triangle z u v]
  by_cases hxin : x' ∈ Metric.ball c r
  · exact .inl ⟨i,fun z hz => h₀ _ _ he'.2 (by linarith [hd.1])
      (by linarith [bound z x' x hz hxin hd.2.1])⟩
  by_cases hyin : y' ∈ Metric.ball c r
  · exact .inl ⟨j,fun z hz => h₁ _ _ he'.2 (by linarith [hd.1])
      (by linarith [bound z y' y hz hyin hd.2.2])⟩
  exact .inr ⟨Metric.isOpen_ball,plane_boundary c hr,hxin,hyin,Subset.rfl⟩

def Within (B : Set A) (V : A × Plane → Plane) (a : A) (γ : ℝ → Plane) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ E ∈ 𝓝[Prod.fst ⁻¹' B] (a,γ 0,γ 1), ∃ cs : List Plane,
    let bs := ballWord (A := A) (δ+δ) cs
    bs ≠ [] ∧ Definable sourceAtoms E ∧ E ⊆ Prod.fst ⁻¹' B ∧ (∀ b ∈ bs, b.Named sourceAtoms ∧ Suitable V E b) ∧
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (graph V E bs) ∧
    (∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph V E bs S)) ∧
    ∀ (a' : A) (T : ℝ) (η : ℝ → Plane),
      (a' ∈ B → dist a' a < δ → Near γ η 0 1 0 T δ → (a',η 0,η T) ∈ E ∧ Tracks a' η bs 0 T) ∧
      (Tracks a' η bs 0 T → Near γ η 0 1 0 T ε)

theorem localized_within {γ : ℝ → Plane} (hm : Recovery.MonotoneFamily sourceAtoms V)
    (hr : ∀ a, Regular (fun z => V (a,z))) (hv : DefMap sourceAtoms univ V)
    (hb : Definable sourceAtoms B) (hc : ContinuousOn γ (Icc 0 1))
    (h₀ : ContinuousWithinAt V (Prod.fst ⁻¹' B) (a,γ 0)) (h₁ : ContinuousWithinAt V (Prod.fst ⁻¹' B) (a,γ 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Within B V a γ := by
  intro ε hε
  obtain ⟨F,hf,hF,ρ,hρ,hs⟩ := endpoint_neighborhood (L := sourceAtoms) h₀ h₁ hx hy
  let E := F ∩ Prod.fst ⁻¹' B
  have hE : Definable sourceAtoms E := hF.inter (DefMap.var.fst.test hb)
  have he : E ∈ 𝓝[Prod.fst ⁻¹' B] (a,γ 0,γ 1) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds hf) self_mem_nhdsWithin
  obtain ⟨μ,hμ,hsub⟩ := Metric.mem_nhds_iff.mp hf
  let δ := min ε (min ρ μ) / 4
  have hδ : 0 < δ := div_pos (lt_min hε (lt_min hρ hμ)) (by norm_num)
  have hδ₁ : δ+(δ+δ) ≤ ε := by
    have hh : 4*δ ≤ ε := by dsimp [δ]; linarith [min_le_left ε (min ρ μ)]
    linarith
  have hδ₂ : 4*δ ≤ min ρ μ := by dsimp [δ]; linarith [min_le_right ε (min ρ μ)]
  have hδρ : δ+δ ≤ ρ := by linarith [min_le_left ρ μ]
  have hδμ : δ ≤ μ := by linarith [min_le_right ρ μ]
  obtain ⟨cs,hcs⟩ := balls_cover hc zero_lt_one hδ
  let bs := ballWord (A := A) (δ+δ) cs
  have hn : bs ≠ [] := by simpa [bs,ballWord] using hcs.ne_nil zero_lt_one
  have hd : ∀ b ∈ bs, b.Named sourceAtoms ∧ Suitable V E b := by
    intro b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨ballBlock_named _ _,hs _ (add_pos hδ hδ) hδρ c⟩
  obtain ⟨hdepth,hgraph,hfirst⟩ := itinerary source_tests hm hr hv hE
    (fun b hb => (hd b hb).1) (fun b hb => (hd b hb).2) hn
  refine ⟨δ,hδ,E,he,cs,hn,hE,inter_subset_right,hd,hdepth,hgraph,hfirst,fun a' T η => ⟨?_,?_⟩⟩
  · intro hb' ha hnear
    have htrack := (inBalls_tracks a').mp (hcs.near hnear)
    refine ⟨⟨hsub ?_,hb'⟩,htrack⟩
    obtain ⟨f,_,_,hf₀,hf₁,hdist⟩ := hnear
    have hleft := hdist 0 (left_mem_Icc.mpr zero_le_one)
    have hright := hdist 1 (right_mem_Icc.mpr zero_le_one)
    rw [hf₀] at hleft
    rw [hf₁] at hright
    change max (dist a' a) (max (dist (η 0) (γ 0)) (dist (η T) (γ 1))) < μ
    exact (max_lt ha (max_lt hleft hright)).trans_le hδμ
  intro ht
  exact hcs.matching ((inBalls_tracks a').mpr ht) (hcs.ne_nil zero_lt_one) hδ₁

end Speissegger.COne.Planar
