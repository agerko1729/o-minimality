module

public import PeriodCech.RegularGluing
public import PeriodCech.RegularGraph
public import PeriodCech.Input

@[expose] public section

/-!
# Presenting a relative algebraic period by finitely many charts and fractions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes Size Triangulating
open Volumes hiding Fits

namespace RegularGluing

variable {a m : ℕ} (A : RegularGluing a m)

theorem param_iff (i : Fin m) (z : RealSpace (a+A.dim i)) :
    z ∈ A.data.paramGraph i ↔ Fin.append (suffix z) (initial z) ∈ (A.param i).graph := by
  simp only [RegularMap.graph,mem_ofPred_eq,initial_append,suffix_append]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x,A.slot _ _,A.parameter _ _,he,hx⟩
  rintro ⟨x,y,h,hx,hy⟩
  exact ⟨x,(congrArg Subtype.val ((A.param i).unique (A.parameter _ _) h)).trans hy,hx⟩

/-- Initial costs are read on each affine chart, independently
of the base relation and chosen Betti classes. -/
structure Bounded (U : Set (RealSpace a)) (k N j : ℕ) : Prop where
  slots : Fits N j a
  count : Fits N j m
  degree : Fits N j k
  size : ∀ i, Fits N j (a+A.dim i)
  guard : Low N j (· ∈ U)
  domain : ∀ i, Low N j (· ∈ A.domain i)
  part : ∀ i, Low N j (· ∈ Subtype.val '' A.relative i)
  param : ∀ i, (A.param i).Bounded N j
  change : ∀ i l, (A.change i l).Bounded N j

namespace Bounded

variable {A} {U : Set (RealSpace a)} {k N j : ℕ} (h : A.Bounded U k N j)

include h in
theorem input : A.data.Input U k N (j+5) := by
  have he : j ≤ j+5 := by omega
  refine ⟨fun c => (h.size c).widen he,h.slots.widen he,h.degree.widen he,h.count.widen he,
    h.guard.widen he,fun c => ?_,fun c => (h.part c).widen he,fun c d => ?_⟩
  · have hp := (A.param c).tests (h.param c) (h.domain c)
    have hm := hp.copy ((Copy.right a (A.dim c)).append (Copy.left a (A.dim c)))
    exact hm.iff (fun z => (A.param_iff c z).symm)
  exact (A.change c d).tests (h.change c d) (h.domain c)

def geometry : Diagram.Geometry (A.data.family U).diagram k (height N (j+13)) := h.input.geometry

def presentation (Ω : Diagram.Charted.Forms (A.data.charts U).coords) (hb : Ω.Bounded k N j)
    (hr : ∀ t ∈ U, Ω.Regular t k) (hc : ∀ t ∈ U, Closed Ω t k) : Presentation a A.data.Space N (j+13) :=
  h.input.presentation Ω (hb.widen (by omega)) hr hc

end Bounded

end RegularGluing
end SharpPeriods.Cech
