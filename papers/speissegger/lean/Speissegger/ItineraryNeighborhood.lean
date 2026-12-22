module

public import Speissegger.Itinerary
public import Speissegger.ItineraryMatching

@[expose] public section

/-!
# Localized transition representatives along arbitrary paths

An itinerary neighborhood is sandwiched between two uniform oriented
neighborhoods of the path. The outer tolerance is arbitrary. The path
need not be definable, simple, regular in the interior, or traced by
the flow of the reference field.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin

namespace Speissegger.Itinerary

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {d : ℕ} {a : A}
  {γ : ℝ → Plane}

/-- An arbitrarily small oriented neighborhood can be specified by
an ordered list of balls and a joint parameter-endpoint neighborhood.
The physical transition and first-hit graphs in that neighborhood
are definable in the common expansion. -/
def Localized (V : A × Plane → Plane) (a : A) (γ : ℝ → Plane) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ E ∈ 𝓝 (a,γ 0,γ 1), ∃ cs : List Plane,
    let bs := ballWord (A := A) (δ+δ) cs
    bs ≠ [] ∧ Definable sourceAtoms E ∧ (∀ b ∈ bs, b.Named sourceAtoms ∧ Suitable V E b) ∧
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (graph V E bs) ∧
    (∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph V E bs S)) ∧
    ∀ (a' : A) (T : ℝ) (η : ℝ → Plane),
      (dist a' a < δ → Near γ η 0 1 0 T δ → (a',η 0,η T) ∈ E ∧ Tracks a' η bs 0 T) ∧
      (Tracks a' η bs 0 T → Near γ η 0 1 0 T ε)

theorem localized (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    (hc : ContinuousOn γ (Icc 0 1))
    (h₀ : ContinuousAt V (a,γ 0)) (h₁ : ContinuousAt V (a,γ 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Localized V a γ := by
  intro ε hε
  obtain ⟨E,he,hE,ρ,hρ,hs⟩ := endpoint_neighborhood (L := sourceAtoms) h₀ h₁ hx hy
  obtain ⟨μ,hμ,hsub⟩ := Metric.mem_nhds_iff.mp he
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
  obtain ⟨hdepth,hgraph,hfirst⟩ := polynomial_itinerary hp hv hE
    (fun b hb => (hd b hb).1) (fun b hb => (hd b hb).2) hn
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
  exact hcs.matching ((inBalls_tracks a').mpr ht) (hcs.ne_nil zero_lt_one) hδ₁

theorem coefficient_neighborhoods :
    OMinimal sourceAtoms ∧ ExpandsRanExp sourceAtoms ∧ ∀ (d : ℕ)
      (a : Connector.Data d) (γ : ℝ → Plane),
      ContinuousOn γ (Icc 0 1) → coefficientField d (a,γ 0) ≠ 0 →
      coefficientField d (a,γ 1) ≠ 0 → Localized (coefficientField d) a γ := by
  refine ⟨source_oMinimal,common_expansion.expands,fun d a γ hc hx hy => ?_⟩
  exact localized (polynomial_coefficientField d) (coefficientField_definable d) hc
    (analytic_coefficientField d _ (mem_univ _)).continuousAt
    (analytic_coefficientField d _ (mem_univ _)).continuousAt hx hy

end Speissegger.Itinerary
