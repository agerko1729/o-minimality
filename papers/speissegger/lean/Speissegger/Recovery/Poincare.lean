module

public import Speissegger.Recovery.Hemisphere
public import Speissegger.Recovery.SphereLinear

@[expose] public section

/-!
# Global parametric transitions on the Poincaré sphere

One o-minimal expansion works for every degree and every coefficient
vector. The section, chart restrictions, itinerary and target may
vary with the coefficients. No compactness bound is imposed on them.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Connector Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Sphere.Poincare

set_option autoImplicit false

theorem embeds (d : ℕ) : Embeds (field d) normalize (coeffDomain (Data d)) (normalized (field d)) :=
  homogeneous_embeds (fun w _ => analytic_field d w) tangent (fun q r _ z _ => field_scale q r z)

theorem coefficient_returns :
    OMinimal sourceAtoms ∧ ExpandsRanExp sourceAtoms ∧
    ∀ (d : ℕ) (W H : Set (Data d × Space)), Definable sourceAtoms W → Definable sourceAtoms H →
      (∀ w ∈ W, w.2 ∈ globe) → (∀ a, IsPreconnected (sliceAt W a)) →
      (∀ a, Disjoint (sliceAt H a) (sliceAt W a)) →
      Definable sourceAtoms (Sphere.returns (field d) W H) ∧
      Definable sourceAtoms (markedReturns (field d) W H) :=
  ⟨source_oMinimal,common_expansion.expands,fun d _ _ hw hh hs hc hd =>
    ⟨(embeds d).returns hw hh hs hc hd,(embeds d).marked hw hh hs hc hd⟩⟩

theorem coefficient_itineraries :
    OMinimal sourceAtoms ∧ ExpandsRanExp sourceAtoms ∧
    ∀ (d : ℕ) (E : Set (Data d × Pair)) (bs : List (Itinerary.Block (Data d))),
      Definable sourceAtoms E → (∀ b ∈ bs, b.Named sourceAtoms) →
      (∀ b ∈ bs, Itinerary.Suitable (field d) E b) → bs ≠ [] →
      (∃ n, ∀ b ∈ bs, Itinerary.Depth (field d) E b n) ∧
      Definable sourceAtoms (Itinerary.graph (field d) E bs) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (Itinerary.firstGraph (field d) E bs S) :=
  ⟨source_oMinimal,common_expansion.expands,fun d _ _ hE hb hs hn =>
    Itinerary.embedded_itinerary (embeds d) hE hb hs hn⟩

theorem coefficient_neighborhoods :
    OMinimal sourceAtoms ∧ ExpandsRanExp sourceAtoms ∧
    ∀ (d : ℕ) (B : Set (Data d)) (a : Data d) (γ : ℝ → Space),
      IsCompact B → Definable sourceAtoms B → a ∈ B → ContinuousOn γ (Icc 0 1) →
      γ 0 ∈ globe → γ 1 ∈ globe → field d (a,γ 0) ≠ 0 → field d (a,γ 1) ≠ 0 →
      Itinerary.Localized B (field d) a γ := by
  refine ⟨source_oMinimal,common_expansion.expands,fun d B a γ hB hb hab hγ hxg hyg hx hy => ?_⟩
  exact Itinerary.intrinsic_localized hB hb (intrinsic_of_ambient (fun w _ => analytic_field d w))
    (fun q _ => tangent q) hab hγ hxg hyg hx hy

end Speissegger.Sphere.Poincare
