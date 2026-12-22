module

public import Speissegger.QuestionSigns
public import Speissegger.Answer.TimeEnds
public import Speissegger.Answer.Sphere

/-! # Coordinatewise monotonicity forces spherical end limits -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {I : Set ℝ} {f : ℝ → ℝ} {l : Filter ℝ} {a b : Option ℝ}

def OneSided (I : Set ℝ) (l : Filter ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ∀ᶠ s in l, f s ≤ f t) ∨ (∀ t ∈ I, ∀ᶠ s in l, f t ≤ f s)

lemma OneSided.limit {p : ℝ} (h : OneSided I l f) (hi : I ∈ l) (hp : MapClusterPt p l f) :
    Tendsto f l (𝓝 p) := by
  rcases h with h | h
  · have hh (t) (ht : t ∈ I) : p ≤ f t := by
      by_contra hn
      obtain ⟨_,hk,h'⟩ := ((hp.frequently (lt_mem_nhds (lt_of_not_ge hn))).and_eventually (h t ht)).exists
      exact hk.not_ge h'
    refine tendsto_order.mpr ⟨fun x hx => eventually_of_mem hi fun t ht => hx.trans_le (hh t ht),?_⟩
    intro x hx
    obtain ⟨t,hx,ht⟩ := ((hp.frequently (gt_mem_nhds hx)).and_eventually hi).exists
    exact (h t ht).mono fun _ h => h.trans_lt hx
  have hh (t) (ht : t ∈ I) : f t ≤ p := by
    by_contra hn
    obtain ⟨_,hk,h'⟩ := ((hp.frequently (gt_mem_nhds (lt_of_not_ge hn))).and_eventually (h t ht)).exists
    exact hk.not_ge h'
  refine tendsto_order.mpr ⟨?_,fun x hx => eventually_of_mem hi fun t ht => (hh t ht).trans_lt hx⟩
  intro x hx
  obtain ⟨t,hx,ht⟩ := ((hp.frequently (lt_mem_nhds hx)).and_eventually hi).exists
  exact (h t ht).mono fun _ h => hx.trans_le h

lemma one_sided_both (h : MonotoneOn f (times a b) ∨ AntitoneOn f (times a b)) :
    OneSided (times a b) (leftEnd a) f ∧ OneSided (times a b) (rightEnd b) f := by
  rcases h with h | h
  · exact ⟨.inl (fun t ht => eventually_of_mem (left_before ht) fun s hs =>
        h (before_sub ht hs) ht (show s < t from hs.2).le),
      .inr (fun t ht => eventually_of_mem (right_after ht) fun s hs =>
        h ht (after_sub ht hs) (show t < s from hs.1).le)⟩
  exact ⟨.inr (fun t ht => eventually_of_mem (left_before ht) fun s hs =>
      h (before_sub ht hs) ht (show s < t from hs.2).le),
    .inl (fun t ht => eventually_of_mem (right_after ht) fun s hs =>
      h ht (after_sub ht hs) (show t < s from hs.1).le)⟩

theorem spherical_limit {n : Space} {γ : ℝ → Space} (hn : n ∈ sphere)
    (hi : I ∈ l) (hs : MapsTo γ I (Sphere.visible n))
    (h₁ : OneSided I l (fun t => (intoChart n (γ t)).1))
    (h₂ : OneSided I l (fun t => (intoChart n (γ t)).2)) : ∃ p, Tendsto γ l (𝓝 p) := by
  by_cases hc : ∃ p ∈ Sphere.visible n, MapClusterPt p l γ
  · obtain ⟨p,hp,h⟩ := hc
    have hd : ContinuousAt (intoChart n) p := Sphere.read_continuousAt hn hp
    have hl₁ := h.continuousAt_comp hd.fst
    have hl₂ := h.continuousAt_comp hd.snd
    have hh : Tendsto (fun t => intoChart n (γ t)) l (𝓝 (intoChart n p)) :=
      (h₁.limit hi hl₁).prodMk_nhds (h₂.limit hi hl₂)
    refine ⟨_,((Sphere.analytic_paint n _).continuousAt.tendsto.comp hh).congr' ?_⟩
    exact eventually_of_mem hi fun t ht => Sphere.paint_read hn (hs ht)
  refine ⟨pole n,Sphere.globe_compact.tendsto_nhds_of_unique_mapClusterPt
    (eventually_of_mem hi fun t ht => (hs ht).1) ?_⟩
  intro p hp hv
  by_contra h
  exact hc ⟨p,⟨hp,h⟩,hv⟩

end Speissegger.Question
