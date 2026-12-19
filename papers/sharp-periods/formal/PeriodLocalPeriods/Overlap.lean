module

public import PeriodLocalPeriods.Map

@[expose] public section

/-!
# Common affine open neighborhoods of a complex point
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

namespace Patch

variable {S : Space} [LocallyOfFiniteType S.hom] (C : Chart S) (t : Character C.ring)

def fromChart : Patch S where
  ring := C.ring
  nonzero := ⟨⟨1,0,fun h => one_ne_zero (by simpa using congrArg t h : (1:ℂ) = 0)⟩⟩
  enter := C.enter

instance : IsOpenImmersion (fromChart C t).enter.left := C.opened

variable (W U V : Patch S) [IsOpenImmersion U.enter.left] [IsOpenImmersion V.enter.left]

def submap (h : range W.enter.left ⊆ range U.enter.left) : Map W U :=
  ⟨algebraMapOf (lift U.enter W.enter h),by rw [spec_recover,lift_fac]⟩

/-- A local affine overlap through any two complex points
with the same image. No separatedness of the base is needed. -/
theorem overlap (s : U.parameter) (v : V.parameter) (he : U.base s = V.base v) :
    ∃ W : Patch S, IsOpenImmersion W.enter.left ∧ ∃ (g : Map W U) (h : Map W V) (b : W.parameter),
      g.parameter b = s ∧ h.parameter b = v := by
  let x := U.base s
  have hu : origin x ∈ range U.enter.left := ⟨origin s,rfl⟩
  have hv : origin x ∈ range V.enter.left := by rw [show x = V.base v from he]; exact ⟨origin v,rfl⟩
  have ho := (IsOpenImmersion.isOpen_range U.enter.left).inter (IsOpenImmersion.isOpen_range V.enter.left)
  obtain ⟨_,⟨T,hT,rfl⟩,hx,hs⟩ := S.left.isBasis_affineOpens.exists_subset_of_mem_open (show origin x ∈ _ ∩ _ from ⟨hu,hv⟩) ho
  let D := Chart.fromOpen T hT
  have hm : x ∈ range D.map := D.image.superset ((Chart.support_open_eq T hT).superset hx)
  obtain ⟨t,ht⟩ := hm
  let W := fromChart D t
  let b : W.parameter := specMap t
  have hb : W.base b = x := ht
  have hf : range W.enter.left ⊆ range U.enter.left ∩ range V.enter.left :=
    (Chart.support_open_eq T hT).subset.trans hs
  let g := W.submap U (hf.trans inter_subset_left)
  let h := W.submap V (hf.trans inter_subset_right)
  exact ⟨W,inferInstance,g,h,b,(along_inj U.enter) ((g.parameter_eq b).trans hb),
    (along_inj V.enter) ((h.parameter_eq b).trans (hb.trans he))⟩

end Patch
end SharpPeriods.LocalPeriods
