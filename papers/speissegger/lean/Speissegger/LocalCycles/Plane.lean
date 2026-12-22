module

public import Speissegger.LocalCycles.View

@[expose] public section

/-! # Local detectors in the plane -/

noncomputable section
open Set DulacOmin
namespace Speissegger.LocalCycles
open Question
open CycleQuestion (plane)

set_option autoImplicit false

theorem identity_passage (X : Plane → Plane) (S H : Set Plane) (x y : Plane) :
    passage X univ univ id S H x y ↔ stays X S H x y := by
  simp only [passage,id_eq,image_id']
  constructor
  · rintro ⟨T,η,⟨hT,hd,hr,hi,_⟩,h₀,h₁,hh⟩
    refine ⟨h₀ ▸ hh (left_mem_Icc.mpr hT.le),h₁ ▸ hh (right_mem_Icc.mpr hT.le),
      T,η,⟨hT,hd,hr,?_⟩,h₀,h₁⟩
    exact fun t ht => ⟨hh (Ioo_subset_Icc_self ht),(hi t ht).2⟩
  rintro ⟨hx,hy,T,η,h,h₀,h₁⟩
  exact ⟨T,η,⟨h.lt,h.deriv,h.regular,fun t ht => ⟨mem_univ _,(h.inside t ht).2⟩,fun _ _ => mem_univ _⟩,
    h₀,h₁,Recovery.segment_maps h (h₀.symm ▸ hx) (h₁.symm ▸ hy) sdiff_subset⟩

theorem identity_carries {P Q : Set Plane → Prop} (he : ∀ C, Q C ↔ P C) :
    Carries id univ P Q := by
  refine ⟨fun D h => ?_,fun C h _ => ⟨C,(he C).mp h,image_id C⟩⟩
  rw [image_id,he]
  exact h

theorem plane_view (k : ℕ) :
    View (plane k) univ univ id (fun a z => plane k (a,z)) :=
  ⟨polynomial_global k,DefMap.var,continuous_id,Function.injective_id,Subset.rfl,fun _ => mem_univ _,
    fun a => identity_passage (fun z => plane k (a,z)),fun _ => identity_carries (fun _ => CycleQuestion.orbit_iff),
    fun _ => identity_carries (fun _ => CycleQuestion.limit_iff)⟩

end Speissegger.LocalCycles
