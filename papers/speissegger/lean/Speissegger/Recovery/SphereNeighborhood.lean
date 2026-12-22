module

public import Speissegger.Recovery.SphereMatching

@[expose] public section

/-!
# Local spherical transitions along a continuous reference path

The parameter tolerance is relative to the compact parameter set,
so a one-sided family and a singleton family are both allowed.
The path is arbitrary in the interior. Both endpoints are regular
points on the sphere. The allowed transitions and stopped graphs
share one o-minimal expansion.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin Speissegger.Recovery

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {B : Set A} {a : A} {γ : ℝ → Space}

def Localized (B : Set A) (V : A × Space → Space) (a : A) (γ : ℝ → Space) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ E ∈ 𝓝[{w : A × Pair | w.1 ∈ B}] (a,γ 0,γ 1),
    ∃ (D : Space → Set Space) (cs : List Space),
    let bs := ballWord (A := A) D (δ+δ) cs
    bs ≠ [] ∧ Definable sourceAtoms E ∧ (∀ w ∈ E, w.1 ∈ B) ∧
    (∀ b ∈ bs, b.Named sourceAtoms ∧ Suitable V E b) ∧
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (graph V E bs) ∧
    (∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph V E bs S)) ∧
    ∀ (a' : A) (T : ℝ) (η : ℝ → Space),
      (a' ∈ B → dist a' a < δ → Near γ η 0 1 0 T δ → (a',η 0,η T) ∈ E ∧ Tracks a' η bs 0 T) ∧
      (Tracks a' η bs 0 T → Near γ η 0 1 0 T ε)

theorem localized (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe))
    (ht : ∀ m ∈ B, Tangent (fun z => V (m,z))) (hab : a ∈ B)
    (hγ : ContinuousOn γ (Icc 0 1)) (hxg : γ 0 ∈ globe) (hyg : γ 1 ∈ globe)
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Localized B V a γ := by
  intro ε hε
  obtain ⟨F,hf,hF,ρ,hρ,D,hs⟩ := endpoint_neighborhood (L := sourceAtoms)
    (ha _ ⟨hab,hxg⟩).continuousAt (ha _ ⟨hab,hyg⟩).continuousAt (ht _ hab) hxg hyg hx hy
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
    exact ⟨hn,fun a x y he => hs a x y he.1⟩
  have hname := fun b hb => (hd b hb).1
  have hsuit := fun b hb => (hd b hb).2
  have hdepth := itinerary_depth hB hb ha ht hpar (fun b hk => (hname b hk).ambient) hsuit
  have hgraph := graph_definable hc hB hb ha ht hpar hE hname hsuit hn
  have hfirst := fun S (hS : Definable sourceAtoms S) =>
    firstGraph_definable hc hB hb ha ht hpar hE hname hsuit hn hS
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

end Speissegger.Sphere.Itinerary
