module

public import Speissegger.Analytic.Bounds

@[expose] public section

/-! # Definability of analytic itineraries and localized first hits -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.Analytic
open Itinerary Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {B : Set A} {V : A × Plane → Plane} {E : Set (A × Ends)}
    {bs : List (Block A)} {b : Block A} {S : Set (A × Plane)}

theorem certificates_definable (hh : CompactCoverage B) (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (h : ∀ b ∈ bs, b.Named sourceAtoms ∧ Boxed B b) (n : ℕ) :
    Definable sourceAtoms (Prod.fst ⁻¹' B ∩ certificates V n bs) := by
  induction bs with
  | nil =>
    let p := DefMap.var (T := sourceAtoms) (X := A × Ends)
    exact (p.fst.test hb).inter (plane_eq p.snd.fst p.snd.snd)
  | cons b bs ih =>
    obtain ⟨hd,hx⟩ := h b (by simp)
    have hrest := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    have hc := analytic_chains hh hB hb ha hd.inside hx.inside n
    let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
    have he : Prod.fst ⁻¹' B ∩ certificates V n (b :: bs) =
        {w | ∃ z, (w.1,w.2.1) ∈ b.inlet ∧
          (w.1,w.2.1,z) ∈ both B ∩ chains V b.inside n ∧
          (w.1,z) ∈ b.outlet ∧ (w.1,z,w.2.2) ∈ Prod.fst ⁻¹' B ∩ certificates V n bs} := by
      ext ⟨a,x,y⟩
      constructor
      · rintro ⟨hab,z,h₀,hc,h₁,hz⟩
        exact ⟨z,h₀,⟨⟨hab,hx.inlet _ hab h₀,hx.outlet _ hab h₁⟩,hc⟩,h₁,hab,hz⟩
      rintro ⟨z,h₀,⟨_,hc⟩,h₁,hab,hz⟩
      exact ⟨hab,z,h₀,hc,h₁,hz⟩
    rw [he]
    exact (((p.fst.fst.pair p.fst.snd.fst).test hd.inlet).inter
      (((p.fst.fst.pair (p.fst.snd.fst.pair p.snd)).test hc).inter
      (((p.fst.fst.pair p.snd).test hd.outlet).inter
        ((p.fst.fst.pair (p.snd.pair p.fst.snd.snd)).test hrest)))).ex

theorem graph_definable (hh : CompactCoverage B) (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hE : Definable sourceAtoms E) (he : E ⊆ Prod.fst ⁻¹' B)
    (h : ∀ b ∈ bs, b.Named sourceAtoms ∧ Boxed B b ∧ Suitable V E b) (hne : bs ≠ []) :
    Definable sourceAtoms (Itinerary.graph V E bs) := by
  obtain ⟨n,hn⟩ := itinerary_depth hB hb ha he h
  have hgraph : Itinerary.graph V E bs = E ∩ (Prod.fst ⁻¹' B ∩ certificates V n bs) := by
    refine Set.ext fun ⟨a,x,y⟩ => and_congr_right fun hE => ⟨?_,fun hc => hc.2.realizes hne⟩
    rintro ⟨T,γ,hγ,rfl,rfl,htrack⟩
    exact ⟨he hE,htrack.certificate hγ hE le_rfl le_rfl hn⟩
  rw [hgraph]
  exact hE.inter (certificates_definable hh hB hb ha (fun b hb => ⟨(h b hb).1,(h b hb).2.1⟩) n)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem boxed_stop (hb : ∀ b ∈ bs, Boxed B b) : ∀ b ∈ stop S bs, Boxed B b := by
  induction bs with
  | nil => simp [stop]
  | cons b bs ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · have h := hb b (by simp)
      exact ⟨h.inlet,fun a ha _ hz => h.inside a ha hz.1,
        fun a ha _ hz => h.outlet a ha hz.1,h.ambient⟩
    exact ih (fun l hl => hb l (List.mem_cons_of_mem _ hl)) k hk

theorem itinerary (hh : CompactCoverage B) (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hE : Definable sourceAtoms E) (he : E ⊆ Prod.fst ⁻¹' B)
    (h : ∀ b ∈ bs, b.Named sourceAtoms ∧ Boxed B b ∧ Suitable V E b) (hne : bs ≠ []) :
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (Itinerary.graph V E bs) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph V E bs S) := by
  refine ⟨itinerary_depth hB hb ha he h,graph_definable hh hB hb ha hE he h hne,fun S hS => ?_⟩
  have h₁ := stop_blocks (fun b hb => (h b hb).1) (fun b hb => (h b hb).2.2) hS
  have h₂ := boxed_stop (S := S) (fun b hb => (h b hb).2.1)
  let p := DefMap.var (T := sourceAtoms) (X := A × Ends)
  rw [firstGraph_eq]
  exact (graph_definable hh hB hb ha hE he (fun b hk => ⟨(h₁ b hk).1,h₂ b hk,(h₁ b hk).2⟩)
    (stop_ne_nil S hne)).inter ((p.fst.pair p.snd.snd).test hS)

end Speissegger.Analytic
