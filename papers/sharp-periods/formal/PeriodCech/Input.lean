module

public import PeriodCech.Graphs
public import PeriodCech.Geometry

@[expose] public section

/-!
# A finite atlas yields a quantitative presentation of relative periods
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Boxes Topology

namespace Gluing

variable {a m : ℕ} (G : Gluing a m)

open Volumes hiding Fits
open Size

/-- A signed polynomial test budget in the Euclidean input
variables, before forming intersections. -/
structure Input (U : Set (RealSpace a)) (k N j : ℕ) : Prop where
  size : ∀ c, Fits N j (a+G.dim c)
  slots : Fits N j a
  degree : Fits N j k
  count : Fits N j m
  guard : Signs U (height N j)
  param : ∀ c, Signs (G.paramGraph c) (height N j)
  part : ∀ c, Signs (G.partSet c) (height N j)
  changes : ∀ c d, Signs (G.changeGraph c d) (height N j)

theorem omit_copy (a n p : ℕ) : Copy (@omitSlots a n p) :=
  ((Copy.right a n).comp (Copy.left (a+n) p)).append (Copy.right (a+n) p)

namespace Input

variable {G} {U : Set (RealSpace a)} {k N j : ℕ} (h : G.Input U k N j)

include h in
theorem bounds : (G.charts U).Bounds k N (j+2) := by
  have hx : Fits N j (height N j) := le_rfl
  have hy := ((hx.add hx).add hx).widen (q := j+2) (by omega)
  have t c := (Tests.pull h.guard (Copy.left a (G.dim c))).inter (h.param c)
  refine ⟨fun c => (h.size c).widen (by omega),h.slots.widen (by omega),h.degree.widen (by omega),
    h.count.widen (by omega),h.guard.mono (hx.widen (by omega)),fun c => ?_,fun c d => ?_⟩
  · rw [relative_eq,relative_inter]
    exact ((t c).inter (Tests.pull (h.part c) (Copy.right a (G.dim c)))).mono hy
  rw [overlap_eq,overlap_inter]
  exact ((Tests.pull (t c) (Copy.left (a+G.dim c) (G.dim d))).inter
    (Tests.pull (h.changes c d) (omit_copy _ _ _))).mono hy

def geometry : Diagram.Geometry (G.family U).diagram k (height N (j+8)) := h.bounds.geometry

/-- Assemble the diagram, its ordinary Betti pairing and its
scalar periods from the gluing and a finite local cocycle. -/
def presentation (Ω : Diagram.Charted.Forms (G.charts U).coords) (hb : Ω.Bounded k N j)
    (hr : ∀ t ∈ U, Ω.Regular t k) (hc : ∀ t ∈ U, Closed Ω t k) : Presentation a G.Space N (j+8) :=
  h.bounds.presentation Ω (hb.widen (by omega)) hr hc

end Input

end Gluing
end SharpPeriods.Cech
