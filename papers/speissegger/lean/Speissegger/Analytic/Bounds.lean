module

public import Speissegger.Recovery.Returns
public import Speissegger.ItineraryNeighborhood

@[expose] public section

/-! # Uniform bounds for analytic itineraries inside a square -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.Analytic
open Itinerary Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {B : Set A} {V : A × Plane → Plane} {E : Set (A × Ends)}
    {bs : List (Block A)} {b : Block A}

/-- The larger set used in the excursion argument may approach its
own frontier. Its closure stays inside the domain of the chart. -/
structure Boxed (B : Set A) (b : Block A) : Prop where
  inlet : within B b.inlet
  inside : within B b.inside
  outlet : within B b.outlet
  ambient : ∀ a ∈ B, closure (sliceAt b.ambient a) ⊆ Metric.ball 0 1

theorem block_depth (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hE : E ⊆ Prod.fst ⁻¹' B)
    (hdef : b.Named sourceAtoms) (hbox : Boxed B b) (hsuit : Suitable V E b) :
    ∃ n, Depth V E b n := by
  let W := {z : A × Plane | z.2 ∈ closure (sliceAt b.ambient z.1)} ∩ b.ambientᶜ
  have hW : Definable sourceAtoms W := hdef.ambient.slice_closure.inter hdef.ambient.compl
  obtain ⟨n,hn⟩ := analytic_subsegment_depth hB hb ha hW
  refine ⟨n,fun a γ T s t hγ he hs hst ht hx hi hy => ?_⟩
  let X := fun p => V (a,p)
  have hab : a ∈ B := hE he
  have hseg : Segment X (sliceAt b.inside a) γ s t :=
    ⟨hst,fun _ hz => hγ.deriv _ (Icc_subset_Icc hs ht hz),
      fun _ hz => hγ.regular _ (Icc_subset_Icc hs ht hz),hi⟩
  rcases hsuit a _ _ he with ⟨i,hu⟩ | ⟨ho,hc,h₀,h₁,hsub⟩
  · apply Leg.chain
    apply hseg.leg i
    intro q hq
    apply hu
    rcases hq.1.eq_or_lt with rfl | hl
    · exact .inl (.inl hx)
    rcases hq.2.eq_or_lt with rfl | hr
    · exact .inr hy
    exact .inl (.inr (hi _ ⟨hl,hr⟩))
  let D := sliceAt b.ambient a
  have hfront : sliceAt W a = frontier D := by
    rw [frontier,ho.interior_eq]
    rfl
  obtain ⟨u,v,_,hus,htv,_,h₀',h₁',hf⟩ :=
    extend_visit hγ ho h₀ h₁ hs hst ht (fun _ hr => hsub (hseg.inside _ hr))
  rw [← hfront] at h₀' h₁' hc
  have hsq : sliceAt W a ⊆ Metric.ball 0 1 := fun _ hp => hbox.ambient a hab hp.1
  have hd : Disjoint D (sliceAt W a) := Set.disjoint_left.mpr fun _ hd hw => hw.2 hd
  exact hn a hab D _ γ u v s t hc hsq
    (segment_maps hf (hsq h₀') (hsq h₁') (subset_closure.trans (hbox.ambient a hab)))
    hd hf h₀' h₁' hus htv (hd.mono_left hsub) hseg

theorem itinerary_depth (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hE : E ⊆ Prod.fst ⁻¹' B)
    (h : ∀ b ∈ bs, b.Named sourceAtoms ∧ Boxed B b ∧ Suitable V E b) :
    ∃ n, ∀ b ∈ bs, Depth V E b n := by
  induction bs with
  | nil => exact ⟨0,by simp⟩
  | cons b bs ih =>
    obtain ⟨hd,hx,hs⟩ := h b (by simp)
    obtain ⟨n,hn⟩ := block_depth hB hb ha hE hd hx hs
    obtain ⟨m,hm⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨max n m,fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hn.mono (le_max_left _ _)
    exact (hm _ hk).mono (le_max_right _ _)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem boxed_tracks {a : A} {γ : ℝ → Plane} {s t : ℝ} (ha : a ∈ B) (hn : bs ≠ [])
    (hb : ∀ b ∈ bs, Boxed B b) (ht : Tracks a γ bs s t) :
    MapsTo γ (Icc s t) (Metric.ball 0 1) := by
  induction bs generalizing s with
  | nil => exact (hn rfl).elim
  | cons b bs ih =>
    obtain ⟨r,hr,hx,hi,hy,hh⟩ := ht
    have h := hb b (by simp)
    intro u hu
    rcases lt_trichotomy u r with hl | rfl | hg
    · rcases hu.1.eq_or_lt with rfl | hsu
      · exact h.inlet _ ha hx
      exact h.inside _ ha (hi _ ⟨hsu,hl⟩)
    · exact h.outlet _ ha hy
    have hn' : bs ≠ [] := by
      intro he
      rw [he] at hh
      exact (lt_of_lt_of_le hg hu.2).ne hh
    exact ih hn' (fun b h => hb b (List.mem_cons_of_mem _ h)) hh ⟨hg.le,hu.2⟩

end Speissegger.Analytic
