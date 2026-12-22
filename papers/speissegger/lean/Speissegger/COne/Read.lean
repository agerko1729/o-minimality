module

public import Speissegger.COne.Unique
public import Speissegger.Frechet.Arm

@[expose] public section

/-!
# Reading a coordinate-monotone C¹ trajectory

The descriptions use exactly the same physical shape
and Fréchet comparison as the analytic chart argument.
Uniqueness need only hold along regular solutions.
-/

noncomputable section
open Set Dulac Hilbert16 DulacOmin.Returns Speissegger.Frechet
open Geometry

namespace Speissegger.COne.Planar

set_option autoImplicit false

variable {X : Plane → Plane} {H O : Set Plane} {i : Bool} {x y z u : Plane} {r s t ε : ℝ}
  {γ : ℝ → Plane} {M : Gauge}

def RegularOn (X : Plane → Plane) (O : Set Plane) := ∀ z ∈ O, X z ≠ 0 → ContDiffAt ℝ 1 X z

theorem ray_unique (h : Ray X H i x y) (k : Ray X H i x z)
    (hX : RegularOn X O) (hO : H ⊆ O) (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O)
    (he : axis i y = axis i z) : y = z := by
  obtain ⟨t,γ,h,hi,h₀,h₁⟩ := h
  obtain ⟨v,η,k,ki,k₀,k₁⟩ := k
  have hγ := Recovery.segment_maps h (h₀.symm ▸ hx) (h₁.symm ▸ hy) hO
  have hη := Recovery.segment_maps k (k₀.symm ▸ hx) (k₁.symm ▸ hz) hO
  have hg (s) (hs : s ∈ Icc 0 (min t v)) : Solution X γ s := by
    have ht := Icc_subset_Icc_right (min_le_left t v) hs
    exact ⟨h.deriv s ht,hX _ (hγ ht) (h.regular s ht)⟩
  have hf (s) (hs : s ∈ Icc 0 (min t v)) : Solution X η s := by
    have ht := Icc_subset_Icc_right (min_le_right t v) hs
    exact ⟨k.deriv s ht,hX _ (hη ht) (k.regular s ht)⟩
  have eq := Solution.unique hg hf (h₀.trans k₀.symm) (right_mem_Icc.mpr (le_min h.lt.le k.lt.le))
  have hl : t = v := by
    rcases le_total t v with ha | ha
    · rw [min_eq_left ha] at eq
      apply ki.inj k.deriv ⟨h.lt.le,ha⟩ (right_mem_Icc.mpr k.lt.le)
      change axis i (η t) = axis i (η v)
      rwa [← eq,h₁,k₁]
    rw [min_eq_right ha] at eq
    apply hi.inj h.deriv (right_mem_Icc.mpr h.lt.le) ⟨k.lt.le,ha⟩
    change axis i (γ t) = axis i (γ v)
    rwa [eq,h₁,k₁]
  subst v
  simpa only [min_self,h₁,k₁] using eq

theorem reads_unique (h : Reads X O i x y r z) (k : Reads X O i x y r u)
    (ha : RegularOn X O) (hx : x ∈ O) : z = u := by
  have he := h.2.2.trans k.2.2.symm
  rcases h.2.1 with hh | hh <;> rcases k.2.1 with hk | hk
  · exact hh.trans hk.symm
  · exact (hk.distinct ((congrArg (axis i) hh.symm).trans he)).elim
  · exact (hh.distinct ((congrArg (axis i) hk.symm).trans he.symm)).elim
  exact ray_unique hh hk ha Subset.rfl hx h.1 k.1 he

theorem reads_value (h : Reads X O i x y r z) (ha : RegularOn X O) (hx : x ∈ O) :
    shape X O i x y r = z :=
  reads_unique (Classical.epsilon_spec ⟨z,h⟩) h ha hx

theorem axis_shape (hi : Axis X i γ s t) (h : Segment X H γ s t)
    (ha : RegularOn X O) (hm : MapsTo γ (Icc s t) O) :
    ∃ g, Change g 0 1 s t ∧ EqOn (shape X O i (γ s) (γ t)) (γ ∘ g) I := by
  obtain ⟨g,hg,hr⟩ := hi.read h hm
  exact ⟨g,hg,fun _ hz => reads_value (hr _ hz) ha (hm (left_mem_Icc.mpr h.lt.le))⟩

theorem ray_shape (h : Ray X H i x y) (ha : RegularOn X O)
    (hx : x ∈ O) (hy : y ∈ O) (hh : H ⊆ O) :
    ContinuousOn (shape X O i x y) I ∧
      ∀ r ∈ I, ∀ z, shape X O i x y r = z ↔ Reads X O i x y r z := by
  obtain ⟨t,γ,h,hi,rfl,rfl⟩ := h
  obtain ⟨g,hg,hr⟩ := hi.read h (Recovery.segment_maps h hx hy hh)
  have hc : ContinuousOn γ (Icc 0 t) := fun u hu => (h.deriv u hu).continuousAt.continuousWithinAt
  refine ⟨(hc.comp hg.cont hg.maps).congr (fun _ hz => reads_value (hr _ hz) ha hx),?_⟩
  intro r hz z
  refine ⟨fun he => ?_,fun hh => reads_value hh ha hx⟩
  rw [← he,reads_value (hr r hz) ha hx]
  exact hr _ hz

theorem arm_regular (ha : RegularOn X O) (hx : x ∈ O) (hy : y ∈ O) (hh : H ⊆ O)
    (hst : s < t) : Arm M γ X H i ε x y s t ↔
    Ray X H i x y ∧ Near (M.φ ∘ γ ∘ linear s t) (M.φ ∘ shape X O i x y) ε := by
  constructor
  · rintro ⟨_,T,η,h,hi,rfl,rfl,hn⟩
    obtain ⟨g,hg,he⟩ := axis_shape hi h ha (Recovery.segment_maps h hx hy hh)
    exact ⟨⟨T,η,h,hi,rfl,rfl⟩,((close_change (change_linear hst) hg).mpr hn).congr (fun _ hz => congrArg M.φ (he hz))⟩
  rintro ⟨⟨T,η,h,hi,rfl,rfl⟩,hn⟩
  obtain ⟨g,hg,he⟩ := axis_shape hi h ha (Recovery.segment_maps h hx hy hh)
  exact ⟨hst,T,η,h,hi,rfl,rfl,(close_change (change_linear hst) hg).mp (hn.congr (fun _ hz => congrArg M.φ (he hz).symm))⟩

end Speissegger.COne.Planar
