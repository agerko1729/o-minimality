module

public import Speissegger.COne.Compatible
public import Speissegger.COne.Domain
public import Speissegger.COne.Scale

@[expose] public section

/-!
# Globally subanalytic C¹ planar families

Time is existential. The parameter set and phase fibres
may be noncompact. No joint continuity in the parameters
is required. Only the velocity graph on its domain must
be globally subanalytic. The section and masks can use
the full common expansion.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly
open DulacOmin DulacOmin.Returns

namespace Speissegger.COne

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {D W H : Set (A × Plane)}

theorem SubanalyticCoverage.global_monotone (h : SubanalyticCoverage)
    (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V) :
    Recovery.MonotoneFamily sourceAtoms (D.indicator V) := by
  obtain ⟨hcompat,hdef⟩ := global_indicator Projects.plane hv
  exact h.monotone hcompat hr.extended hdef

theorem SubanalyticCoverage.monotone_on (h : SubanalyticCoverage)
    (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hh : Definable sourceAtoms H) (i : Bool) :
    Definable sourceAtoms (Cone.mono V (H ∩ D) (Geometry.axis i)) := by
  rw [← mono_domain]
  exact h.global_monotone hv hr DefMap.var hh i

theorem SubanalyticCoverage.marks_on (h : SubanalyticCoverage)
    (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (markedReturns V (W ∩ D) (H ∩ D)) := by
  rw [← marks_domain]
  exact global_marks source_tests (h.global_monotone hv hr) hr.extended
    (indicator_definable hv.definable) hw hh hc hd

theorem SubanalyticCoverage.returns_on (h : SubanalyticCoverage)
    (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (returns V (W ∩ D) (H ∩ D)) :=
  returns_definable_of_marks (h.marks_on hv hr hw hh hc hd)

end Speissegger.COne
