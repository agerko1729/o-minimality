module

public import Speissegger.Frechet.Ray

@[expose] public section

/-! # The physical shape of an oriented coordinate passage -/

noncomputable section
open Set Dulac Hilbert16 DulacOmin.Returns
namespace Speissegger.Frechet
open Geometry

variable {X : Plane → Plane} {H O : Set Plane} {i : Bool} {x y z u : Plane} {r s t : ℝ}
  {γ : ℝ → Plane}

/-- Positive passages to the prescribed coordinate, together with
the starting point. No time variable occurs in this test. -/
def Reads (X : Plane → Plane) (O : Set Plane) (i : Bool) (x y : Plane) (r : ℝ) (z : Plane) :=
  z ∈ O ∧ (z = x ∨ Ray X O i x z) ∧ axis i z = linear (axis i x) (axis i y) r

theorem Ray.distinct (h : Ray X H i x y) : axis i x ≠ axis i y := by
  obtain ⟨t,γ,h,hi,rfl,rfl⟩ := h
  exact fun he => h.lt.ne (hi.inj h.deriv (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) he)

theorem Reads.unique (h : Reads X O i x y r z) (k : Reads X O i x y r u)
    (ha : AnalyticOnNhd ℝ X O) (hx : x ∈ O) : z = u := by
  have he := h.2.2.trans k.2.2.symm
  rcases h.2.1 with hh | hh <;> rcases k.2.1 with hk | hk
  · exact hh.trans hk.symm
  · exact (hk.distinct ((congrArg (axis i) hh.symm).trans he)).elim
  · exact (hh.distinct ((congrArg (axis i) hk.symm).trans he.symm)).elim
  exact hh.unique hk ha Subset.rfl hx h.1 k.1 he

def shape (X : Plane → Plane) (O : Set Plane) (i : Bool) (x y : Plane) (r : ℝ) : Plane :=
  Classical.epsilon (Reads X O i x y r)

theorem Reads.value (h : Reads X O i x y r z) (ha : AnalyticOnNhd ℝ X O) (hx : x ∈ O) :
    shape X O i x y r = z :=
  Reads.unique (Classical.epsilon_spec ⟨z,h⟩) h ha hx

theorem Axis.read (hi : Axis X i γ s t) (h : Segment X H γ s t)
    (hm : MapsTo γ (Icc s t) O) :
    ∃ g, Change g 0 1 s t ∧ ∀ r ∈ I, Reads X O i (γ s) (γ t) r (γ (g r)) := by
  obtain ⟨g,hg,_,he⟩ := (hi.coordinate h).inverse
  refine ⟨g,hg,fun r hr => ?_⟩
  have ht := hg.maps hr
  refine ⟨hm ht,?_,?_⟩
  · rcases ht.1.eq_or_lt with he | hl
    · exact .inl (congrArg γ he.symm)
    have hk : Segment X O γ s t :=
      ⟨h.lt,h.deriv,h.regular,fun _ hu => hm (Ioo_subset_Icc_self hu)⟩
    exact .inr (ray_of_segment (hk.restrict le_rfl hl ht.2)
      (fun _ hu => hi _ (Icc_subset_Icc_right ht.2 hu)))
  have hn := sub_ne_zero.mpr (ray_of_segment h hi).distinct.symm
  have hh : axis i (γ (g r)) - axis i (γ s) = r * (axis i (γ t) - axis i (γ s)) :=
    (div_eq_iff hn).mp (he _ hr)
  unfold linear
  linarith only [hh]

theorem Axis.shape (hi : Axis X i γ s t) (h : Segment X H γ s t)
    (ha : AnalyticOnNhd ℝ X O) (hm : MapsTo γ (Icc s t) O) :
    ∃ g, Change g 0 1 s t ∧ EqOn (shape X O i (γ s) (γ t)) (γ ∘ g) I := by
  obtain ⟨g,hg,hr⟩ := hi.read h hm
  exact ⟨g,hg,fun _ hz => (hr _ hz).value ha (hm (left_mem_Icc.mpr h.lt.le))⟩

theorem Ray.shape (h : Ray X H i x y) (ha : AnalyticOnNhd ℝ X O)
    (hx : x ∈ O) (hy : y ∈ O) (hh : H ⊆ O) :
    ContinuousOn (shape X O i x y) I ∧
      ∀ r ∈ I, ∀ z, shape X O i x y r = z ↔ Reads X O i x y r z := by
  obtain ⟨t,γ,h,hi,rfl,rfl⟩ := h
  obtain ⟨g,hg,hr⟩ := hi.read h (Recovery.segment_maps h hx hy hh)
  have hc : ContinuousOn γ (Icc 0 t) := fun u hu => (h.deriv u hu).continuousAt.continuousWithinAt
  refine ⟨(hc.comp hg.cont hg.maps).congr (fun _ hz => (hr _ hz).value ha hx),?_⟩
  intro r hz z
  refine ⟨fun he => ?_,fun hh => hh.value ha hx⟩
  rw [← he,(hr r hz).value ha hx]
  exact hr _ hz

end Speissegger.Frechet
