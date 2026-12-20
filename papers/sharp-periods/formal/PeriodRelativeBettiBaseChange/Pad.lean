module

public import PeriodRelativeBettiBaseChange.Scale

@[expose] public section

/-!
# A continuous semialgebraic coordinate block supported on an affine chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open SharpLN.LN Set Topology Filter Stokes.Description Hyperdescent
open scoped Classical Topology
namespace Padding

variable {X : Type} [TopologicalSpace X] (C : Patch X)

def pad (x : X) : Option (Fin C.dim) → ℝ :=
  if h : x ∈ range C.f then map h.choose.val else 0

theorem on (x : C.region) : pad C (C.f x) = map x.val := by
  let h := mem_range_self (f := C.f) x
  have eq : h.choose = x := C.open'.injective h.choose_spec
  rw [pad,dite_eq_left h,eq]

theorem off {x : X} (h : x ∉ range C.f) : pad C x = 0 := dite_eq_right h

theorem support (x : X) : 0 < pad C x none ↔ x ∈ range C.f := by
  constructor
  · intro h
    by_contra e
    rw [off C e] at h
    exact lt_irrefl _ h
  rintro ⟨y,rfl⟩
  rw [on]
  exact marker _

def read (z : Option (Fin C.dim) → ℝ) (i : Fin C.dim) := z (some i) / z none

theorem read_on (x : C.region) : read C (pad C (C.f x)) = x.val := by
  rw [on]
  exact funext (recovers _)

theorem injects (x y : X) (hx : x ∈ range C.f) (he : pad C x = pad C y) : x = y := by
  obtain ⟨v,rfl⟩ := (support C y).mp (he ▸ (support C x).mpr hx)
  obtain ⟨u,rfl⟩ := hx
  exact congrArg C.f (Subtype.ext ((read_on C u).symm.trans ((congrArg (read C) he).trans (read_on C v))))

theorem continuous_pad [T2Space X] (h : IsClosed C.region) : Continuous (pad C) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ range C.f
  · obtain ⟨y,rfl⟩ := hx
    apply C.open'.continuousAt_iff.mp
    have he : pad C ∘ C.f = map ∘ Subtype.val := funext (on C)
    rw [he]
    exact (cont.comp continuous_subtype_val).continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro r hr
  obtain ⟨K,hK,he⟩ := far i hr
  let S := C.f '' (Subtype.val ⁻¹' K)
  have hS : IsClosed S := ((h.isClosedEmbedding_subtypeVal.isCompact_preimage hK).image C.open'.continuous).isClosed
  have h' : x ∉ S := fun ⟨y,_,hy⟩ => hx ⟨y,hy⟩
  filter_upwards [hS.isOpen_compl.mem_nhds h'] with y hy
  rw [off C hx,Pi.zero_apply,Real.dist_eq,sub_zero]
  by_cases hh : y ∈ range C.f
  · obtain ⟨z,rfl⟩ := hh
    rw [on]
    exact he _ fun hz => hy ⟨z,hz,rfl⟩
  rw [off C hh,Pi.zero_apply,abs_zero]
  exact hr

end Padding

end SharpPeriods.RelativeBetti.BaseChange
