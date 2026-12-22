module

public import Speissegger.COne.Localized
public import Speissegger.COne.SmoothRules

@[expose] public section

/-!
# Exact strict Fréchet cuts for planar C¹ fields

The tolerance is a variable in the endpoint relation.
An extra obstacle may vary within the common expansion.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns Speissegger.Frechet Speissegger.Itinerary

namespace Speissegger.COne.Planar

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {B P : Set A} {a : A} {δ : ℝ}
  {M : Gauge} {γ : ℝ → Plane} {S : Set (A × Plane)}

def LocalWithin (P : Set A) (M : Gauge) (V : A × Plane → Plane) (a : A) (γ : ℝ → Plane) : Prop :=
  ∃ B ∈ 𝓝[P] a, B ⊆ P ∧ Definable sourceAtoms B ∧ ∃ δ > (0:ℝ),
    ∀ S, Definable sourceAtoms S →
      Definable sourceAtoms (cut M V γ B δ S) ∧
      Definable sourceAtoms {w ∈ cut M V γ B δ S | (w.1.1,w.1.2.2) ∈ S}

theorem within_of_itinerary (hp : Definable sourceAtoms P) (hm : M.Compatible) (hc : ContinuousOn γ Frechet.I) {E : Set (A × Ends)} {bs : List (Itinerary.Block A)} (hδ : 0 < δ)
    (hd : ∀ S, Definable sourceAtoms S → Definable sourceAtoms (passages M V (fun _ => γ) E bs S))
    (hk : ∀ a' T η, a' ∈ P → dist a' a < δ → Itinerary.Near γ η 0 1 0 T δ →
      (a',η 0,η T) ∈ E ∧ Itinerary.Tracks a' η bs 0 T) : LocalWithin P M V a γ := by
  obtain ⟨U,hU,hdef,hs⟩ := Itinerary.named_neighborhood (L := sourceAtoms) (Metric.ball_mem_nhds a hδ)
  let B := U ∩ P
  have hB : B ∈ 𝓝[P] a := inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin
  have hb := hdef.inter hp
  obtain ⟨τ,hτ,ht⟩ := M.uniform hm (isCompact_Icc.image_of_continuousOn hc) hδ
  refine ⟨B,hB,inter_subset_right,hb,τ,hτ,fun S hS => ?_⟩
  let w := DefMap.var (T := sourceAtoms) (X := (A × Ends) × ℝ)
  have ht : Definable sourceAtoms (cut M V γ B τ S) := by
    have hcut := (w.fst.fst.test hb).inter
      ((((DefMap.const 0).less w.snd).inter (w.snd.less (DefMap.const τ))).inter (hd S hS))
    convert hcut using 1
    refine Set.ext fun ⟨⟨a',x,y⟩,ε⟩ => and_congr_right fun hb => and_congr_right fun hε => ?_
    constructor
    · rintro ⟨T,η,h,hx,hy,ho,hn⟩
      have hnear : Itinerary.Near γ η 0 1 0 T δ := by
        obtain ⟨f,hc,hm,h₀,h₁,hdist⟩ := hn
        exact ⟨f,hc,hm,h₀,h₁,fun q hq =>
          ht _ (mem_image_of_mem _ hq) _ ((hdist q hq).trans hε.2)⟩
      obtain ⟨he,htr⟩ := hk a' T η hb.2 (hs hb.1) hnear
      rw [hx,hy] at he
      exact ⟨he,T,η,h,hx,hy,htr,ho,hn⟩
    rintro ⟨_,T,η,h,hx,hy,_,ho,hn⟩
    exact ⟨T,η,h,hx,hy,ho,hn⟩
  exact ⟨ht,ht.inter ((w.fst.fst.pair w.fst.snd.snd).test hS)⟩

theorem exact_passages (hm : Recovery.MonotoneFamily sourceAtoms V)
    (hr : ∀ a, Regular (field V a)) (hv : DefMap sourceAtoms univ V)
    {μ : A → ℝ → Plane} (hb : Definable sourceAtoms B) (hg : Reference B μ)
    {E : Set (A × Ends)} {bs : List (Block A)}
    (hE : Definable sourceAtoms E) (he : E ⊆ Prod.fst ⁻¹' B) (hn : bs ≠ [])
    (hk : ∀ b ∈ bs, b.Named sourceAtoms ∧ Suitable V E b) (hS : Definable sourceAtoms S) :
    Definable sourceAtoms (passages M V μ E bs S) := by
  obtain ⟨n,hd⟩ := global_split source_tests hr hv (fun b h => (hk b h).1.ambient) (fun b h => (hk b h).2)
  exact (smooth_rules hb .full hm hr).passages hg hE he hn
    (fun b h => ⟨(hk b h).1,fun _ _ => subset_univ _⟩) hd hS

theorem exact_local_within (hm : Recovery.MonotoneFamily sourceAtoms V)
    (hr : ∀ a, Regular (field V a)) (hv : DefMap sourceAtoms univ V)
    (hp : Definable sourceAtoms P) (hM : M.Compatible)
    (hg : DefMap sourceAtoms Frechet.I γ) (hc : ContinuousOn γ Frechet.I)
    (h₀ : ContinuousWithinAt V (Prod.fst ⁻¹' P) (a,γ 0))
    (h₁ : ContinuousWithinAt V (Prod.fst ⁻¹' P) (a,γ 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : LocalWithin P M V a γ := by
  obtain ⟨δ,hδ,E,_,cs,hn,hE,he,hk,_,_,_,hb⟩ := localized_within hm hr hv hp hc h₀ h₁ hx hy 1 zero_lt_one
  exact within_of_itinerary hp hM hc hδ
    (fun _ hS => exact_passages hm hr hv hp (reference_const hp hg hc) hE he hn hk hS)
    (fun a' T η => (hb a' T η).1)

theorem exact_local (hm : Recovery.MonotoneFamily sourceAtoms V)
    (hr : ∀ a, Regular (field V a)) (hv : DefMap sourceAtoms univ V)
    (hM : M.Compatible) (hg : DefMap sourceAtoms Frechet.I γ) (hc : ContinuousOn γ Frechet.I)
    (h₀ : ContinuousAt V (a,γ 0)) (h₁ : ContinuousAt V (a,γ 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Local M V a γ := by
  obtain ⟨B,hB,_,hh⟩ := exact_local_within hm hr hv .full hM hg hc
    h₀.continuousWithinAt h₁.continuousWithinAt hx hy
  rw [nhdsWithin_univ] at hB
  exact ⟨B,hB,hh⟩

end Speissegger.COne.Planar
