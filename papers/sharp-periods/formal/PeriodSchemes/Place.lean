module

public import PeriodSchemes.Displayed
public import PeriodSchemes.Regular
public import PeriodSchemes.Family

@[expose] public section

/-!
# The topology, boundary and parameter on each affine chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

namespace Frame

variable {X Y : Space} {m : ℕ} {C : Cover X m} (E : Frame C)
  {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (B : AffineRings.Affine K)
  (f : Y ⟶ X) [IsClosedImmersion f.left]

def place (i : Fin m) (x : (E.data p B f).domain i) : Point X :=
  (C.chart i).map (unframe (E i) x)

theorem embedding (i : Fin m) : Topology.IsOpenEmbedding (E.place p B f i) :=
  (C.chart i).embedding.comp (displayHomeo (E i)).symm.isOpenEmbedding

theorem image (i : Fin m) : range (E.place p B f i) = range (C.chart i).map :=
  (displayHomeo (E i)).symm.surjective.range_comp _

theorem same (i j : Fin m) (x : Displayed (E i)) (y : Displayed (E j)) :
    (E.data p B f).same i j x y ↔ E.place p B f i x = E.place p B f j y := by
  change ((C.chart i).changes (C.chart j) (E i) (E j)).real.relation x y ↔ _
  rw [Cech.ComplexMap.real_iff,← coords_unframe (E i) x,← coords_unframe (E j) y]
  exact Chart.identifies _ _ _ _ _ _

theorem within (i : Fin m) (x : Displayed (E i)) :
    x ∈ (E.data p B f).relative i ↔ E.place p B f i x ∈ range (along f) := by
  change Sphere.read x.val ∈ values (E i) (sectionCut f (C.chart i).enter).some.ideal ↔ _
  rw [← coords_unframe (E i) x]
  exact SectionCut.contains _ _ _

theorem base (i : Fin m) (x : Displayed (E i)) :
    (E.data p B f).param i x = slot p B (E.place p B f i x) := by
  let y : Cech.realSet (univ : Set (Sphere.CSpace B.number)) := (E.complex p B f).real.slot i x
  have h : ((C.chart i).param (E i) p B).real.relation x y :=
    (E.complex p B f).real.parameter i x
  rw [Cech.ComplexMap.real_iff,← coords_unframe (E i) x,Chart.param_iff] at h
  exact (Sphere.write_read _).symm.trans (congrArg Sphere.write h.symm)

end Frame
end SharpPeriods.Schemes
