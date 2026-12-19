module

public import PeriodCech.Arrows
public import PeriodDiagram.Motion

@[expose] public section

/-!
# Quantitative geometry of a family with finitely many charts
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

/-- Only the original charts, their relative parts, and graphs
of pairwise coordinate changes need descriptions. The diagonal
graphs include the domains of the charts. -/
structure Bounds (k N j : ℕ) : Prop where
  size : ∀ c, Fits N j (a+G.dim c)
  slots : Fits N j a
  degree : Fits N j k
  count : Fits N j m
  guard : Signs U (height N j)
  relative : ∀ c, Signs (G.meeting c 0) (height N j)
  changes : ∀ c d, Signs (G.transition c d) (height N j)

namespace Bounds

variable {G} {k N j : ℕ} (h : G.Bounds k N j)

include h

theorem width : Fits N (j+1) (m+1) := (h.count.add (Fits.one N)).widen (by omega)

theorem small : G.coords.Small k (height N (j+6)) := by
  refine ⟨fun i => (h.size (G.atNode i)).widen (by omega),h.slots.widen (by omega),
    h.degree.widen (by omega),?_,fun i l => ?_⟩
  · exact (node_count m).trans (((Fits.two N).pow h.width).widen (by omega))
  exact (show (shape m).edges i l ≤ 1 by dsimp [shape]; split <;> omega).trans
    ((Fits.one N).widen (by omega))

theorem meets (c : Fin m) (v : Vertex m) : Signs (G.meeting c v) (height N (j+4)) := by
  refine Fin.cases ?_ (fun d => ?_) v
  · exact (h.relative c).mono (Fits.widen (show Fits N j _ from le_rfl) (by omega))
  rw [overlap]
  have hd : Fits N j (G.dim d) := (Nat.le_add_left _ _).trans (h.size d)
  have hu := ((h.size c).add hd).project (le_refl (height N j) : Fits N j _)
  exact (Tests.exBlock (h.changes c d)).mono (hu.widen (by omega))

theorem loci (i : Index m) : Signs (G.node i) (height N (j+5)) := by
  rw [node_eq]
  have hs := Tests.all (fun v : setAt i => h.meets (G.atNode i) v.val)
  have hc : Fits N (j+1) (Fintype.card (setAt i)) := by
    refine le_trans ?_ h.width
    simpa using (Finset.card_le_univ (setAt i))
  exact hs.mono ((hc.mul (show Fits N (j+4) _ from le_rfl)).widen (by omega))

end Bounds

end Family.Charts
end SharpPeriods.Cech
