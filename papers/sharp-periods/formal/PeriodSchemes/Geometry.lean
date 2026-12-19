module

public import PeriodSchemes.Atlas
public import PeriodAffineRings.Equations

@[expose] public section

/-!
# Semialgebraic geometry of the scheme diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Cech

namespace Regions

variable {X Y : Space} {m : ℕ} {C : Schemes.Cover X m} {f : Y ⟶ X}
  (T : Regions C f) {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K) (E : AffineRings.Layout (T.covering p).cochains) (k N : ℕ)

/-- The coefficient and incidence graphs are semialgebraic
automatically. The topological atlas supplies cancellation. -/
def diagramGeometry (h : E.Adequate k N) : Diagram.Geometry E.bundle k N where
  coords := E.coords
  small := h.small
  valid := univ
  guard := ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩
  locus := h.loci
  maps := h.maps
  cancel _ ht := ((T.realization p E univ).fiber ht).cancel

def geometry : Diagram.Geometry E.bundle k (E.size k) :=
  T.diagramGeometry p E k (E.size k) (E.adequate k).choose_spec

def layout [Algebra.FiniteType ℂ K] : AffineRings.Layout (T.covering p).cochains :=
  AffineRings.layout _

end Regions
end SharpPeriods.Schemes
