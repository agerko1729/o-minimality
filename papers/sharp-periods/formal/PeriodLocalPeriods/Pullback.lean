module

public import PeriodLocalPeriods.Adapt
public import PeriodEmbeddings.LiftAtlas

@[expose] public section

/-!
# The inverse-image cover on the base-changed family
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

namespace Patch.Map

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {V U : Patch S} (h : Map V U)
  (A : Atlas p f U) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

def regions : Regions (h.cover p A.cover) (V.mark p f) :=
  letI := locallyFinite (V.projection p)
  letI := separated (V.projection p)
  (h.cover p A.cover).regions _

/-- Base change preserves the labels of the intersection
diagram. Any choice of coordinates on the new base works. -/
def atlas (E : AffineRings.Affine V.ring) : Atlas p f V where
  count := A.count
  cover := h.cover p A.cover
  regions := h.regions A
  layout := Embeddings.layout ((h.regions A).covering (V.projection p)) E
    (fun i => AffineRings.affine ((h.regions A) i).ring)

end Patch.Map
end SharpPeriods.LocalPeriods
