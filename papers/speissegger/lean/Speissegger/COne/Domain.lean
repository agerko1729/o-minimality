module

public import Speissegger.COne.Marked

@[expose] public section

/-!
# Restricting to the original open phase domain

On a regular segment the field extended by zero always
has nonzero velocity. The entire trajectory therefore
lies in the original domain, including both endpoints.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly
open DulacOmin DulacOmin.Returns

namespace Speissegger.COne

set_option autoImplicit false

variable {A : Type} {V : A × Plane → Plane} {D W H : Set (A × Plane)}

def RegularDomain (D : Set (A × Plane)) (V : A × Plane → Plane) :=
  ∀ a, IsOpen (sliceAt D a) ∧ ContDiffOn ℝ 1 (fun z => V (a,z)) (sliceAt D a)

theorem RegularDomain.extended (h : RegularDomain D V) (a : A) :
    Regular (fun z => D.indicator V (a,z)) := by
  intro z hz
  have hm : (a,z) ∈ D := by
    by_contra he
    exact hz (indicator_of_notMem he V)
  have hn := (h a).1.mem_nhds hm
  have he : (fun t => D.indicator V (a,t)) =ᶠ[𝓝 z] (fun t => V (a,t)) :=
    eventually_of_mem hn fun t ht => indicator_of_mem (show (a,t) ∈ D from ht) V
  exact ((h a).2.contDiffAt hn).congr_of_eventuallyEq he

theorem on_domain {a : A} {γ : ℝ → Plane} {t : ℝ} :
    Segment (fun z => D.indicator V (a,z)) (sliceAt H a) γ 0 t ↔
    (a,γ 0) ∈ D ∧ (a,γ t) ∈ D ∧ Segment (fun z => V (a,z)) (sliceAt (H ∩ D) a) γ 0 t := by
  constructor
  · intro h
    have hm (s) (hs : s ∈ Icc 0 t) : (a,γ s) ∈ D := by
      by_contra he
      exact h.regular s hs (indicator_of_notMem he V)
    have he (s) (hs : s ∈ Icc 0 t) := indicator_of_mem (hm s hs) V
    exact ⟨hm _ (left_mem_Icc.mpr h.lt.le),hm _ (right_mem_Icc.mpr h.lt.le),h.lt,
      fun s hs => (h.deriv s hs).congr_deriv (he s hs),fun s hs => he s hs ▸ h.regular s hs,
      fun s hs => ⟨h.inside s hs,hm s (Ioo_subset_Icc_self hs)⟩⟩
  rintro ⟨h₀,h₁,h⟩
  have hm (s) (hs : s ∈ Icc 0 t) : (a,γ s) ∈ D := by
    rcases hs.1.eq_or_lt with rfl | hl
    · exact h₀
    rcases hs.2.eq_or_lt with rfl | hr
    · exact h₁
    exact (h.inside s ⟨hl,hr⟩).2
  have he (s) (hs : s ∈ Icc 0 t) := indicator_of_mem (hm s hs) V
  exact ⟨h.lt,fun s hs => (h.deriv s hs).congr_deriv (he s hs).symm,
    fun s hs => (he s hs).symm ▸ h.regular s hs,fun s hs => (h.inside _ hs).1⟩

theorem marks_domain : markedReturns (D.indicator V) W H = markedReturns V (W ∩ D) (H ∩ D) := by
  ext ⟨⟨a,x,y⟩,z⟩
  constructor
  · rintro ⟨hx,hy,t,γ,h,rfl,rfl,hz⟩
    obtain ⟨hdx,hdy,h'⟩ := on_domain.mp h
    exact ⟨⟨hx,hdx⟩,⟨hy,hdy⟩,t,γ,h',rfl,rfl,hz⟩
  rintro ⟨⟨hx,hdx⟩,⟨hy,hdy⟩,t,γ,h,rfl,rfl,hz⟩
  exact ⟨hx,hy,t,γ,on_domain.mpr ⟨hdx,hdy,h⟩,rfl,rfl,hz⟩

theorem mono_domain (i : Bool) :
    Cone.mono (D.indicator V) H (Geometry.axis i) = Cone.mono V (H ∩ D) (Geometry.axis i) := by
  ext ⟨a,x,y⟩
  constructor
  · rintro ⟨t,γ,ht,h₀,h₁,hγ⟩
    refine ⟨t,γ,ht,h₀,h₁,fun s hs => ?_⟩
    obtain ⟨hd,hh,hn⟩ := hγ s hs
    have hm : (a,γ s) ∈ D := by
      by_contra he
      change Geometry.axis i (D.indicator V (a,γ s)) ≠ 0 at hn
      rw [indicator_of_notMem he V,map_zero] at hn
      exact hn rfl
    have he := indicator_of_mem hm V
    exact ⟨hd.congr_deriv he,⟨hh,hm⟩,he ▸ hn⟩
  rintro ⟨t,γ,ht,h₀,h₁,hγ⟩
  refine ⟨t,γ,ht,h₀,h₁,fun s hs => ?_⟩
  obtain ⟨hd,⟨hh,hm⟩,hn⟩ := hγ s hs
  have he := indicator_of_mem hm V
  exact ⟨hd.congr_deriv he.symm,hh,he.symm ▸ hn⟩

end Speissegger.COne
