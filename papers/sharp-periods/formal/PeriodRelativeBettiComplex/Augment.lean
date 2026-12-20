module

public import PeriodRelativeBettiComplex.Cone

@[expose] public section

/-!
# The quasi-isomorphism criterion for an augmentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

namespace Rows

variable (R : Rows)

theorem quasi (h : R.total.Acyclic) : R.augment.Quasi := by
  intro k
  constructor
  · intro v hv he
    obtain ⟨x,hx,he⟩ := he
    have hv' : v ∈ R.tail.total.cycles (k+1-1) := by rwa [add_sub_cancel_right]
    obtain ⟨_,_,w,hw,_,hd⟩ := R.equations (-x) v h (Submodule.neg_mem _ hx) hv'
      (by rw [map_neg,he,add_neg_cancel])
    exact ⟨-w,Submodule.neg_mem _ hw,(map_neg _ _).trans hd⟩
  intro x hx
  obtain ⟨y,hy,w,hw,he,hd⟩ := R.equations x 0 h hx.1 (Submodule.zero_mem _) (by
    rw [Map.zero,zero_add];exact hx.2)
  exact ⟨w,⟨hw,neg_eq_zero.mp hd⟩,y,hy,eq_sub_of_add_eq' he⟩

theorem acyclic (h : R.augment.Quasi) : R.total.Acyclic := by
  intro k z hz
  obtain ⟨x,hx,v,hv,rfl⟩ := R.unpack hz.1
  have hh : R.d (R.pack x v) = R.pack 0 0 := hz.2.trans R.pack_zero.symm
  obtain ⟨he,hd⟩ := R.pack_inj _ _ ((R.pack_d _ _).symm.trans hh)
  have ht : -v ∈ R.tail.total.cycles (k-1) := (R.tail.total.cycles _).neg_mem ⟨hv,neg_eq_zero.mp hd⟩
  have hx' : x ∈ (R.row 0).grade (k-1+1) := by rwa [sub_add_cancel]
  have hd' : (R.row 0).d x = R.augment (-v) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right he
  obtain ⟨w,hw,hd,hr⟩ := h.lift ht hx' hd'
  rw [sub_add_cancel] at hw hr
  obtain ⟨y,hy,he⟩ := hr
  refine ⟨R.pack y w,R.pack_grade _ _ hy (by rwa [add_sub_cancel_right]),?_⟩
  change R.d _ = _
  rw [pack_d,he,add_sub_cancel,show R.tail.d w = -v from hd,neg_neg]

theorem acyclic_iff : R.total.Acyclic ↔ R.augment.Quasi := ⟨R.quasi,R.acyclic⟩

end Rows

end SharpPeriods.Hyperdescent
