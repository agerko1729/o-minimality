module

public import PeriodCech.Bounds
public import PeriodCech.Presentation
public import PeriodCech.Equation

@[expose] public section

/-!
# Čech period presentations constructed from single charts and coordinate changes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Boxes

namespace Family.Charts

variable {m a : ℕ} {X : Type} [TopologicalSpace X] {B : Bundle (RealSpace a) X}
  {U : Set (RealSpace a)} {F : Family B U m} (G : F.Charts)

open Volumes hiding Fits
open Size

theorem source_copy (a n p : ℕ) : Copy (@source a n p) :=
  (Copy.left a (n+p)).append ((Copy.left n p).comp (Copy.right a (n+p)))

theorem regroup_copy (a n p : ℕ) : Copy (@regroup a n p) :=
  (source_copy a n p).append ((Copy.right n p).comp (Copy.right a (n+p)))

namespace Bounds

variable {G} {k N j : ℕ} (h : G.Bounds k N j)

include h in
theorem arrows (i l : Index m) (e : (shape m).Edge i l) :
    Signs (G.coords.arrows i l e) (height N (j+6)) := by
  rw [arrow]
  have hl := Tests.pull (h.loci l) (source_copy a (G.dim (G.atNode l)) (G.dim (G.atNode i)))
  have hc := Tests.pull (h.changes (G.atNode l) (G.atNode i)) (regroup_copy a _ _)
  exact (hl.inter hc).mono (((show Fits N (j+5) _ from le_rfl).add
    (show Fits N j _ from le_rfl)).widen (by omega))

def geometry : Diagram.Geometry F.diagram k (height N (j+6)) :=
  F.placement.realization.geometry G.coords h.small
    (h.guard.mono (Fits.widen (show Fits N j _ from le_rfl) (by omega)))
    (fun i => (h.loci i).mono (Fits.widen (show Fits N (j+5) _ from le_rfl) (by omega)))
    (fun i l e => ⟨_,h.arrows i l e,fun _ _ _ => Iff.rfl⟩)

def presentation (Ω : Diagram.Charted.Forms G.coords) (hb : Ω.Bounded k N j)
    (hr : ∀ t ∈ U, Ω.Regular t k) (hc : ∀ t ∈ U, Closed Ω t k) : Presentation a X N (j+6) where
  bundle := B
  used := U
  count := m
  family := F
  diagram := F.diagram
  realization := F.placement.realization
  dimension := k
  base := h.geometry
  valid := Subset.rfl
  forms := Ω
  bounded := hb.widen (by omega)
  equations t ht := (cocycle_iff _ _ _).mpr ⟨hr t ht,hc t ht⟩

end Bounds

end Family.Charts
end SharpPeriods.Cech
