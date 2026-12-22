module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A one-sided criterion for monotonicity

A continuous real function cannot descend while at every interior
point arbitrarily near right neighbors attain at least its value.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.CompactPaths

set_option autoImplicit false

def Rises (f : ℝ → ℝ) (x : ℝ) :=
  ∀ u, x < u → ∃ v ∈ Ioo x u, f x ≤ f v

variable {f : ℝ → ℝ} {a b : ℝ}

lemma monotone_of_rises (hc : ContinuousOn f (Icc a b)) (hr : ∀ x ∈ Ioo a b, Rises f x) :
    MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  by_contra! h
  obtain ⟨c,hc₁,hc₂⟩ := exists_between h
  have hk := hc.mono (Icc_subset_Icc hx.1 hy.2)
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' hxy hk ⟨hc₁,hc₂⟩
  let S := Icc x y ∩ f ⁻¹' Ici c
  have hm : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hk.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have ht' : t ∈ S := ⟨Ioo_subset_Icc_self ht,he.ge⟩
  obtain ⟨r,⟨hr₁,hr₂⟩,hmax⟩ := hm.exists_isGreatest ⟨t,ht'⟩
  have hxr : x < r := ht.1.trans_le (hmax ht')
  have hry : r < y := lt_of_le_of_ne hr₁.2 (by rintro rfl; exact hc₁.not_ge hr₂)
  obtain ⟨v,hv,hh⟩ := hr r ⟨hx.1.trans_lt hxr,hry.trans_le hy.2⟩ y hry
  exact hv.1.not_ge (hmax ⟨⟨(hxr.trans hv.1).le,hv.2.le⟩,le_trans hr₂ hh⟩)

lemma antitone_of_no_rise (hc : ContinuousOn f (Icc a b)) (hr : ∀ x ∈ Ioo a b, ¬ Rises f x) :
    AntitoneOn f (Icc a b) := by
  have hm : MonotoneOn (fun t => - f t) (Icc a b) := by
    apply monotone_of_rises hc.neg
    intro x hx u hu
    have hh := hr x hx
    unfold Rises at hh
    push Not at hh
    obtain ⟨y,hy,hf⟩ := hh
    obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hu hy)
    exact ⟨v,⟨hv,hv'.trans_le (min_le_left _ _)⟩,
      neg_le_neg (hf v ⟨hv,hv'.trans_le (min_le_right _ _)⟩).le⟩
  exact fun x hx y hy hxy => neg_le_neg_iff.mp (hm hx hy hxy)

def OneWay (f : ℝ → ℝ) (a b : ℝ) := MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)

theorem oneWay_of_rise (S : Set ℝ) (hc : ContinuousOn f (Icc a b))
    (hr : ∀ x ∈ Ioo a b, x ∈ S ↔ Rises f x)
    (hi : Ioo a b ⊆ interior S ∪ interior Sᶜ) : OneWay f a b := by
  by_cases hb : Ioo a b ⊆ S
  · exact .inl (monotone_of_rises hc fun x hx => (hr x hx).mp (hb hx))
  obtain ⟨y,hy,hny⟩ := not_subset.mp hb
  have hy' : y ∈ interior Sᶜ := (hi hy).resolve_left (fun h => hny (interior_subset h))
  refine .inr (antitone_of_no_rise hc fun x hx he => ?_)
  have hm := (hr x hx).mpr he
  have hx' : x ∈ interior S := (hi hx).resolve_right (fun h => interior_subset h hm)
  obtain ⟨z,_,h₁,h₂⟩ := isPreconnected_Ioo (interior S) (interior Sᶜ)
    isOpen_interior isOpen_interior hi ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  exact interior_subset h₂ (interior_subset h₁)

end Speissegger.CompactPaths
