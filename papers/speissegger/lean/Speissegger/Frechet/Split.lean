module

public import Speissegger.Frechet.SplitChain

@[expose] public section

/-! # Uniform physical subdivisions for full trajectory itineraries -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Itinerary Recovery

variable {A : Type} {B : Set A} {V : A × Plane → Plane}
  {E : Set (A × Ends)} {b : Block A} {bs : List (Block A)} {n m : ℕ}

def SplitDepth (V : A × Plane → Plane) (E : Set (A × Ends)) (b : Block A) (n : ℕ) : Prop :=
  ∀ (a : A) (γ : ℝ → Plane) (T s t : ℝ),
    let X := fun p => V (a,p)
    Segment X univ γ 0 T → (a,γ 0,γ T) ∈ E → 0 ≤ s → s < t → t ≤ T →
    (a,γ s) ∈ b.inlet → (∀ q ∈ Ioo s t, (a,γ q) ∈ b.inside) → (a,γ t) ∈ b.outlet →
    Split X γ n s t

theorem SplitDepth.mono (h : SplitDepth V E b n) (hn : n ≤ m) : SplitDepth V E b m :=
  fun a γ T s t hγ he hs hst ht hx hi hy =>
    (h a γ T s t hγ he hs hst ht hx hi hy).mono hn

theorem split_list (h : ∀ b ∈ bs, ∃ n, SplitDepth V E b n) :
    ∃ n, ∀ b ∈ bs, SplitDepth V E b n := by
  induction bs with
  | nil => exact ⟨0,by simp⟩
  | cons b bs ih =>
    obtain ⟨n,hn⟩ := h b (by simp)
    obtain ⟨m,hm⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨max n m,fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hn.mono (le_max_left _ _)
    exact (hm _ hk).mono (le_max_right _ _)

theorem split_block (hsuit : Suitable V E b) (hE : E ⊆ Prod.fst ⁻¹' B)
    (hw : ∀ a ∈ B, ∀ γ u v, let D := sliceAt b.ambient a
      IsOpen D → IsPreconnected (frontier D) → Segment (fun p => V (a,p)) D γ u v →
      γ u ∈ frontier D → γ v ∈ frontier D → Split (fun p => V (a,p)) γ n u v) :
    SplitDepth V E b n := by
  intro a γ T s t X hγ he hs hst ht hx hi hy
  rcases hsuit a _ _ he with ⟨i,hu⟩ | ⟨ho,hc,h₀,h₁,hsub⟩
  · apply Split.mono (n := 0) _ (Nat.zero_le _)
    refine ⟨i,fun q hq => hu (γ q) ?_⟩
    rcases hq.1.eq_or_lt with rfl | hl
    · exact .inl (.inl hx)
    rcases hq.2.eq_or_lt with rfl | hr
    · exact .inr hy
    exact .inl (.inr (hi _ ⟨hl,hr⟩))
  obtain ⟨u,v,_,hus,htv,_,hu,hv,hseg⟩ :=
    extend_visit hγ ho h₀ h₁ hs hst ht (fun _ hr => hsub (hi _ hr))
  exact (hw a (hE he) γ u v ho hc hseg hu hv).restrict hus htv

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem analytic_split (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hE : E ⊆ Prod.fst ⁻¹' B)
    (h : ∀ b ∈ bs, b.Named sourceAtoms ∧ Analytic.Boxed B b ∧ Suitable V E b) :
    ∃ n, ∀ b ∈ bs, SplitDepth V E b n := by
  apply split_list
  intro b hm
  obtain ⟨hdef,hbox,hsuit⟩ := h b hm
  let W := {z : A × Plane | z.2 ∈ closure (sliceAt b.ambient z.1)} ∩ b.ambientᶜ
  have hW : Definable sourceAtoms W := hdef.ambient.slice_closure.inter hdef.ambient.compl
  obtain ⟨n,hn⟩ := analytic_subsegment_depth hB hb ha hW
  refine ⟨n,split_block hsuit hE ?_⟩
  intro a hab γ u v D ho hc hseg hu hv
  have hfront : sliceAt W a = frontier D := by
    rw [frontier,ho.interior_eq]
    rfl
  rw [← hfront] at hu hv hc
  have hsq : sliceAt W a ⊆ Metric.ball 0 1 := fun _ hp => hbox.ambient a hab hp.1
  have hD : D ⊆ Metric.ball 0 1 := subset_closure.trans (hbox.ambient a hab)
  have hg := segment_maps hseg (hsq hu) (hsq hv) hD
  have hd : Disjoint D (sliceAt W a) := Set.disjoint_left.mpr fun _ hd hw => hw.2 hd
  have hk := hn a hab D D γ u v u v hc hsq hg hd hseg hu hv le_rfl le_rfl hd hseg
  have hX : AnalyticOnNhd ℝ (fun p => V (a,p)) (Metric.ball 0 1) := fun p hp =>
    (ha (a,p) ⟨hab,Metric.ball_subset_closedBall hp⟩).comp (analyticAt_const.prod analyticAt_id)
  exact split_chain hX hD hseg hg hv.2 hk

theorem global_split {L : Set Atom} (hb : PlanarBound L)
    (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) (hv : DefMap L univ V)
    (hu : ∀ b ∈ bs, Definable L b.ambient) (hs : ∀ b ∈ bs, Suitable V E b) :
    ∃ n, ∀ b ∈ bs, SplitDepth V E b n := by
  apply split_list
  intro b hm
  let W := {z : A × Plane | z.2 ∈ closure (sliceAt b.ambient z.1)} ∩ b.ambientᶜ
  have hW : Definable L W := (hu b hm).slice_closure.inter (hu b hm).compl
  obtain ⟨n,hn⟩ := global_subsegment_depth hb ha hv hW
  refine ⟨n,split_block (B := univ) (hs b hm) (fun _ _ => mem_univ _) ?_⟩
  intro a _ γ u v D ho hc hseg hu' hv'
  have hfront : sliceAt W a = frontier D := by
    rw [frontier,ho.interior_eq]
    rfl
  rw [← hfront] at hu' hv' hc
  have hd : Disjoint D (sliceAt W a) := Set.disjoint_left.mpr fun _ hd hw => hw.2 hd
  have hk := hn a D D γ u v u v hc hd hseg hu' hv' le_rfl le_rfl hd hseg
  exact split_chain (ha a) (subset_univ _) hseg (fun _ _ => mem_univ _) hv'.2 hk

theorem polynomial_split {L : Set Atom} {d : ℕ} (hb : PlanarBound L)
    (hp : PolynomialFamily d V) (hv : DefMap L univ V)
    (hu : ∀ b ∈ bs, Definable L b.ambient) (hs : ∀ b ∈ bs, Suitable V E b) :
    ∃ n, ∀ b ∈ bs, SplitDepth V E b n :=
  global_split hb hp.analytic hv hu hs

end Speissegger.Frechet
