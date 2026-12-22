module

public import Speissegger.Recovery.SphereDifferential

@[expose] public section

/-! # Regular spherical segments with prescribed open interior -/

noncomputable section
open Set Dulac Hilbert16 DulacOmin

namespace Speissegger.Sphere

set_option autoImplicit false

structure Segment (X : Space → Space) (H : Set Space) (γ : ℝ → Space) (s t : ℝ) : Prop where
  lt : s < t
  deriv : ∀ r ∈ Icc s t, HasDerivAt γ (X (γ r)) r
  regular : ∀ r ∈ Icc s t, X (γ r) ≠ 0
  inside : ∀ r ∈ Ioo s t, γ r ∈ H
  surface : MapsTo γ (Icc s t) globe

def Travel (X : Space → Space) (H : Set Space) (x y : Space) : Prop :=
  ∃ t γ, Segment X H γ 0 t ∧ γ 0 = x ∧ γ t = y

def Marked (X : Space → Space) (H : Set Space) (x y z : Space) : Prop :=
  ∃ t γ, Segment X H γ 0 t ∧ γ 0 = x ∧ γ t = y ∧ z ∈ γ '' Icc 0 t

def Exposed (X : Space → Space) (W H : Set Space) : Prop :=
  ∀ γ t, Segment X H γ 0 t → γ 0 ∈ W → γ t ∈ W →
    ∃ p ∈ globe, p ∉ W ∧ p ∉ γ '' Icc 0 t

abbrev Pair := Space × Space

def markedReturns {A : Type} (V : A × Space → Space) (W H : Set (A × Space)) :
    Set ((A × Pair) × Space) :=
  {w | (w.1.1,w.1.2.1) ∈ W ∧ (w.1.1,w.1.2.2) ∈ W ∧
    Marked (fun b => V (w.1.1,b)) (sliceAt H w.1.1) w.1.2.1 w.1.2.2 w.2}

def returns {A : Type} (V : A × Space → Space) (W H : Set (A × Space)) : Set (A × Pair) :=
  {w | (w.1,w.2.1) ∈ W ∧ (w.1,w.2.2) ∈ W ∧
    Travel (fun b => V (w.1,b)) (sliceAt H w.1) w.2.1 w.2.2}

variable {X : Space → Space} {H : Set Space} {x y z n : Space}
  {γ : ℝ → Space} {η : ℝ → Plane} {s t : ℝ}

theorem Marked.travel (h : Marked X H x y z) : Travel X H x y := by
  obtain ⟨t,γ,h,h₀,h₁,_⟩ := h
  exact ⟨t,γ,h,h₀,h₁⟩

theorem Travel.first (h : Travel X H x y) : Marked X H x y x := by
  obtain ⟨t,γ,h,h₀,h₁⟩ := h
  exact ⟨t,γ,h,h₀,h₁,0,left_mem_Icc.mpr h.lt.le,h₀⟩

theorem read_segment (hn : n ∈ globe) (ht : Tangent X)
    (h : Segment X H γ s t) (hp : pole n ∉ γ '' Icc s t) :
    Returns.Segment (chartField n X) (paint n ⁻¹' H) (fun u => read n (γ u)) s t := by
  have hv (u) (hu : u ∈ Icc s t) : γ u ∈ visible n :=
    ⟨h.surface hu,fun he => hp ⟨u,hu,he⟩⟩
  refine ⟨h.lt,fun u hu => read_deriv hn (h.deriv _ hu) (hv _ hu),?_,?_⟩
  · intro u hu
    rw [chart_regular ht hn,paint_read hn (hv _ hu)]
    exact h.regular _ hu
  intro u hu
  change paint n (read n (γ u)) ∈ H
  rw [paint_read hn (hv _ (Ioo_subset_Icc_self hu))]
  exact h.inside u hu

theorem paint_segment (hn : n ∈ globe) (ht : Tangent X)
    (h : Returns.Segment (chartField n X) (paint n ⁻¹' H) η s t) :
    Segment X H (fun u => paint n (η u)) s t :=
  ⟨h.lt,fun _ hu => paint_deriv hn ht (h.deriv _ hu),
    fun _ hu => (chart_regular ht hn _).mp (h.regular _ hu),
    h.inside,fun _ _ => (paint_visible hn _).1⟩

theorem preconnected_visible (hn : n ∈ globe) (hs : IsPreconnected H) (hv : H ⊆ visible n) :
    IsPreconnected (paint n ⁻¹' H) := by
  have he : paint n ⁻¹' H = read n '' H := by
    ext z
    constructor
    · exact fun hz => ⟨paint n z,hz,read_paint hn z⟩
    rintro ⟨p,hp,rfl⟩
    change paint n (read n p) ∈ H
    rwa [paint_read hn (hv hp)]
  rw [he]
  exact hs.image _ (fun _ hz => (read_continuousAt hn (hv hz)).continuousWithinAt)

end Speissegger.Sphere
