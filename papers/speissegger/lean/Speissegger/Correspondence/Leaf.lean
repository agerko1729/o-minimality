module

public import Speissegger.Correspondence.Infinity
public import Speissegger.Correspondence.Close
public import Speissegger.Recovery.SphereSegment
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# From the two regular limits of an open integral curve to a closed segment

An omitted lower bound means negative infinity. An omitted upper
bound means positive infinity. The interior follows the field with
its given orientation. When both ends lie outside the prescribed
cell, extension through either endpoint within the cell is impossible.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Sphere

def timeSpan (a b : Option ℝ) : Set ℝ :=
  a.elim univ Ioi ∩ b.elim univ Iio

def inlet (a : Option ℝ) : Filter ℝ := a.elim atBot fun t => 𝓝[>] t

def outlet (b : Option ℝ) : Filter ℝ := b.elim atTop fun t => 𝓝[<] t

def Passage (X : Space → Space) (H : Set Space) (x y : Space) : Prop :=
  x ∈ globe ∧ y ∈ globe ∧ X x ≠ 0 ∧ X y ≠ 0 ∧
    ∃ (a b : Option ℝ) (γ : ℝ → Space), (timeSpan a b).Nonempty ∧
      (∀ r ∈ timeSpan a b, HasDerivAt γ (X (γ r)) r ∧ X (γ r) ≠ 0 ∧ γ r ∈ H ∩ globe) ∧
      Tendsto γ (inlet a) (𝓝 x) ∧ Tendsto γ (outlet b) (𝓝 y)

variable {X : Space → Space} {H : Set Space} {γ : ℝ → Space} {s t : ℝ} {x y : Space}

theorem Segment.travel (h : Segment X H γ s t) : Travel X H (γ s) (γ t) := by
  have hs (u) (hu : u ∈ Icc 0 (t-s)) : s+u ∈ Icc s t := by constructor <;> linarith [hu.1,hu.2]
  refine ⟨t-s, fun u => γ (s+u), ?_, by simp, by simp⟩
  refine ⟨sub_pos.mpr h.lt,fun u hu => (h.deriv _ (hs u hu)).comp_const_add s u,
    fun u hu => h.regular _ (hs u hu),?_,fun u hu => h.surface (hs u hu)⟩
  intro u hu
  apply h.inside
  constructor <;> linarith [hu.1,hu.2]

theorem Travel.passage (h : Travel X H x y) : Passage X H x y := by
  obtain ⟨t,γ,h,rfl,rfl⟩ := h
  have h₀ := left_mem_Icc.mpr h.lt.le
  have h₁ := right_mem_Icc.mpr h.lt.le
  exact ⟨h.surface h₀,h.surface h₁,h.regular _ h₀,h.regular _ h₁,some 0,some t,γ,
    nonempty_Ioo.mpr h.lt, fun r hr => ⟨h.deriv _ (Ioo_subset_Icc_self hr),
      h.regular _ (Ioo_subset_Icc_self hr),h.inside r hr,h.surface (Ioo_subset_Icc_self hr)⟩,
    (h.deriv _ h₀).continuousAt.continuousWithinAt,(h.deriv _ h₁).continuousAt.continuousWithinAt⟩

theorem Passage.travel (h : Passage X H x y) (hc : ContinuousAt X x) (hc' : ContinuousAt X y) :
    Travel X H x y := by
  obtain ⟨hx,hy,hx',hy',a,b,γ,hne,hd,hl,hr⟩ := h
  rcases a with _ | s
  · have he : ∀ᶠ r in atBot, r ∈ timeSpan none b := by
      cases b with
      | none => exact .of_forall fun _ => ⟨mem_univ _,mem_univ _⟩
      | some t => exact (eventually_lt_atBot t).mono fun _ h => ⟨mem_univ _,h⟩
    exact (hx' (Endpoint.at_bot (he.mono fun r hr => (hd r hr).1) hc hl)).elim
  rcases b with _ | t
  · have he : ∀ᶠ r in atTop, r ∈ timeSpan (some s) none :=
      (eventually_gt_atTop s).mono fun _ h => ⟨h,mem_univ _⟩
    exact (hy' (Endpoint.at_top (he.mono fun r hr => (hd r hr).1) hc' hr)).elim
  have hst : s < t := nonempty_Ioo.mp hne
  obtain ⟨η,h₀,h₁,he,hη⟩ := Endpoint.close hst (fun r hr => (hd r hr).1) hl hr hc hc'
  have hh (r) (hr : r ∈ Icc s t) : X (η r) ≠ 0 ∧ η r ∈ globe := by
    rcases hr.1.eq_or_lt with e | h₀'
    · rw [← e,h₀]; exact ⟨hx',hx⟩
    rcases hr.2.eq_or_lt with e | h₁'
    · rw [e,h₁]; exact ⟨hy',hy⟩
    rw [he ⟨h₀',h₁'⟩]
    exact ⟨(hd r ⟨h₀',h₁'⟩).2.1,(hd r ⟨h₀',h₁'⟩).2.2.2⟩
  have H' : Segment X H η s t := ⟨hst,hη,fun r hr => (hh r hr).1,
    fun r hr => by rw [he hr]; exact (hd r hr).2.2.1, fun r hr => (hh r hr).2⟩
  simpa only [h₀,h₁] using H'.travel

end Speissegger.Sphere
