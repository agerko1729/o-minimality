module

public import Speissegger.COne.Cutoff
public import Speissegger.COne.Unique

@[expose] public section

/-!
# Separation for fields regular only on an open phase domain

The compact set where the field must be preserved consists of
the actual trajectory and the part of the transversal between
the two proposed crossings.
-/

noncomputable section
open Set Dulac Hilbert16 DulacOmin.Returns

namespace Speissegger.COne

set_option autoImplicit false

variable {X : Plane → Plane} {H W S : Set Plane} {γ : ℝ → Plane} {t : ℝ}

theorem single_global (h : Segment X H γ 0 t) (hX : ContDiff ℝ 1 X)
    (hW : IsPreconnected W) (h₀ : γ 0 ∈ W) (h₁ : γ t ∈ W) (hH : Disjoint H W)
    (htr : Geometry.TransversePiece X S) (hS : Disjoint S W) :
    (γ '' Ioo 0 t ∩ S).Subsingleton := by
  by_cases he : γ 0 = γ t
  · obtain ⟨I,σ,v,hs,hI,hd,hv,ht⟩ := htr
    have hC := periodicOrbit_of_closed h.lt he.symm h.deriv (h.regular _ (left_mem_Icc.mpr h.lt.le))
    rw [hs]
    exact (hC.one_crossing_image hX hI hd hv ht).anti
      (inter_subset_inter (image_mono Ioo_subset_Ico_self) Subset.rfl)
  exact separation hX h.lt h.deriv h.regular (inj_closed h (fun _ _ => hX.contDiffAt) h₀ hH he)
    hW h₀ h₁ (hH.mono_left (image_subset_iff.mpr h.inside)) htr hS

theorem single (h : Segment X H γ 0 t) (hX : Regular X)
    (hW : IsPreconnected W) (h₀ : γ 0 ∈ W) (h₁ : γ t ∈ W) (hH : Disjoint H W)
    (htr : Geometry.TransversePiece X S) (hS : Disjoint S W) :
    (γ '' Ioo 0 t ∩ S).Subsingleton := by
  obtain ⟨I,σ,v,rfl,hI,hσ,hv,ht⟩ := htr
  rintro x ⟨hx,j,hj,hj'⟩ y ⟨hy,k,hk,hk'⟩
  let J := Icc (min j k) (max j k)
  have hJI : J ⊆ I := by
    rcases le_total j k with h' | h'
    · simpa [J,min_eq_left h',max_eq_right h'] using hI.out hj hk
    · simpa [J,min_eq_right h',max_eq_left h'] using hI.out hk hj
  let C := γ '' Icc 0 t ∪ σ '' J
  have hσ' (u) (hu : u ∈ J) := hσ u (hJI hu)
  have hc : IsCompact C := (isCompact_Icc.image_of_continuousOn
      (show ContinuousOn γ (Icc 0 t) from fun u hu => (h.deriv u hu).continuousAt.continuousWithinAt)).union
    (isCompact_Icc.image_of_continuousOn
      (show ContinuousOn σ J from fun u hu => (hσ' u hu).continuousAt.continuousWithinAt))
  have hsub : C ⊆ {x | X x ≠ 0} := by
    rintro z (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
    · exact h.regular u hu
    intro he
    exact ht u (hJI hu) (by simp [he,det])
  obtain ⟨Y,hY,he⟩ := hX.extend hc.isClosed hsub
  have he₁ (u) (hu : u ∈ Icc 0 t) : Y (γ u) = X (γ u) := he (Or.inl ⟨u,hu,rfl⟩)
  have he₂ (u) (hu : u ∈ J) : Y (σ u) = X (σ u) := he (Or.inr ⟨u,hu,rfl⟩)
  have h' : Segment Y H γ 0 t := ⟨h.lt,fun u hu => (he₁ u hu).symm ▸ h.deriv u hu,
    fun u hu => (he₁ u hu).symm ▸ h.regular u hu,h.inside⟩
  have htr : Geometry.TransversePiece Y (σ '' J) :=
    ⟨J,σ,v,rfl,ordConnected_Icc,hσ',hv.mono hJI,fun u hu => by rw [he₂ u hu]; exact ht u (hJI hu)⟩
  exact single_global h' hY hW h₀ h₁ hH htr (hS.mono_left (image_mono hJI))
    ⟨hx,j,⟨min_le_left ..,le_max_left ..⟩,hj'⟩ ⟨hy,k,⟨min_le_right ..,le_max_right ..⟩,hk'⟩

end Speissegger.COne
