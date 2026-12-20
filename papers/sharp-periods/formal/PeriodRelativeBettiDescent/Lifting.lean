module

public import PeriodRelativeBettiDescent.Iso

@[expose] public section

/-!
# The chain lifting criterion for homology equivalences
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set CategoryTheory Cycles IntegralChains
open scoped Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))

def Lifts := ∀ n (c : Chain Y n), down Y n c ∈ (mapping f n.pred).range →
  ∃ d : Chain Y (n+1), c - boundary Y n d ∈ (mapping f n).range

variable (hf : Function.Injective f)

include hf in
theorem closed_iff (n : ℕ) (c : Chain X n) : c ∈ closed X n ↔ mapping f n c ∈ closed Y n := by
  change down X n c = 0 ↔ down Y n _ = 0
  rw [mapping_down,← (mapping f n.pred).map_zero,(mapping_injective f hf _).eq_iff]

include hf in
theorem Lifts.preserves (h : Lifts f) : Preserves f := by
  intro n
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun z hz => ?_)
    obtain ⟨a,rfl⟩ := onto n z
    have he := (cls_map n f a).trans hz
    obtain ⟨b,hb⟩ := (cls_zero n _).mp he
    obtain ⟨d,c,hc⟩ := h (n+1) b ⟨a.1,hb.symm⟩
    apply (cls_zero n a).mpr
    refine ⟨c,mapping_injective f hf n ?_⟩
    rw [← bdry_map,hc,map_sub,squared,sub_zero]
    exact hb
  intro y
  obtain ⟨a,rfl⟩ := onto n y
  obtain ⟨d,c,hc⟩ := h n a.1 (show down Y n a.1 ∈ _ by rw [show down Y n a.1 = 0 from a.2];simp)
  have hs : c ∈ closed X n := (closed_iff f hf n c).mpr (by rw [hc];exact (closed _ _).sub_mem a.2 (boundary_closed d))
  let z : closed X n := ⟨c,hs⟩
  refine ⟨cls _ n z,((cls_map n f z).symm.trans ((cls_eq n _ _).mpr ?_).symm)⟩
  refine ⟨d,?_⟩
  change boundary Y n d = a.1 - mapping f n c
  rw [hc,sub_sub_cancel]

include hf in
theorem Preserves.adjust (h : Preserves f) (n : ℕ) (c : Chain Y n) (hc : down Y n c ∈ (mapping f n.pred).range) :
    ∃ a : Chain X n, c - mapping f n a ∈ closed Y n := by
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n =>
    obtain ⟨b,hb⟩ := hc
    change mapping f n b = boundary Y n c at hb
    have h₀ : b ∈ closed X n := (closed_iff f hf n b).mpr (hb.symm ▸ boundary_closed c)
    let z : closed X n := ⟨b,h₀⟩
    have he : cls X n z = 0 := by
      apply (h.bijective n).1
      rw [map_zero]
      exact (cls_map n f z).symm.trans ((cls_zero n _).mpr ⟨c,hb.symm⟩)
    obtain ⟨d,hd⟩ := (cls_zero n z).mp he
    refine ⟨d,?_⟩
    change boundary Y n _ = 0
    rw [map_sub,bdry_map,show boundary X n d = b from hd,hb,sub_self]

include hf in
theorem Preserves.lifts (h : Preserves f) : Lifts f := by
  intro n c hc
  obtain ⟨a,ha⟩ := h.adjust f hf n c hc
  let z : closed Y n := ⟨_,ha⟩
  obtain ⟨x,hx⟩ := (h.bijective n).2 (cls _ _ z)
  obtain ⟨b,rfl⟩ := onto n x
  obtain ⟨d,hd⟩ := (cls_eq n z _).mp ((cls_map n f b).trans hx).symm
  refine ⟨d,a+b.1,?_⟩
  change boundary Y n d = c - mapping f n a - mapping f n b.1 at hd
  rw [hd,map_add]
  abel

end SharpPeriods.RelativeBetti.Descent
