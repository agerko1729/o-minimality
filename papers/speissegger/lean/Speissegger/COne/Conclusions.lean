module

public import Speissegger.COne.SphereReturns
public import Speissegger.Subanalytic.Uniform

@[expose] public section

/-!
# Jointly globally subanalytic families of C¹ fields

All statements use the same o-minimal expansion. A regular
trajectory has positive duration and nonzero velocity up to
both endpoints. Its interior must stay in the prescribed
mask. Duration is existential and the marked point may be
anywhere on the closed trajectory segment.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

section Plane

variable {V : A × Plane → Plane} {D W H : Set (A × Plane)}

theorem monotone_family (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V) :
    Recovery.MonotoneFamily sourceAtoms (D.indicator V) :=
  Subanalytic.Phase.coverage.global_monotone hv hr

theorem monotone_passages (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hh : Definable sourceAtoms H) (i : Bool) :
    Definable sourceAtoms (Cone.mono V (H ∩ D) (Geometry.axis i)) :=
  Subanalytic.Phase.coverage.monotone_on hv hr hh i

theorem marked_returns (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (Returns.markedReturns V (W ∩ D) (H ∩ D)) :=
  Subanalytic.Phase.coverage.marks_on hv hr hw hh hc hd

theorem first_returns (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (Returns.returns V (W ∩ D) (H ∩ D)) :=
  Subanalytic.Phase.coverage.returns_on hv hr hw hh hc hd

end Plane

namespace Spherical

open Speissegger.Sphere

variable {V : A × Space → Space} {D W H : Set (A × Space)}

theorem projections (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V) :
    ProjectedData (D.indicator V) :=
  projected_data Subanalytic.Phase.coverage hv hr

theorem marked_returns (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : ∀ w ∈ W, w.2 ∈ globe) (hc : ∀ a, IsPreconnected (sliceAt W a))
    (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (Sphere.markedReturns V (W ∩ D) (H ∩ D)) :=
  marks_on Subanalytic.Phase.coverage hv hr hw hh hs hc hd

theorem first_returns (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : ∀ w ∈ W, w.2 ∈ globe) (hc : ∀ a, IsPreconnected (sliceAt W a))
    (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (Sphere.returns V (W ∩ D) (H ∩ D)) :=
  returns_on Subanalytic.Phase.coverage hv hr hw hh hs hc hd

end Spherical

end Speissegger.COne
