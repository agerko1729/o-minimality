module

public import PeriodSchemes.Chart

@[expose] public section

/-!
# Small affine charts above a given base chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

variable {X S : Space} (p : X ⟶ S) (U : Chart S)

def Chart.smaller (C : Chart X) (d : C.ring) : Chart X where
  ring := CommRingCat.of (Away d)
  enter := principal d ≫ C.enter
  opened := inferInstanceAs (IsOpenImmersion ((principal d).left ≫ C.enter.left))

/-- Restrict an affine chart around a complex point until its
whole scheme maps to the specified chart of the target. -/
theorem near (x : Point X) (h : along p x ∈ range U.map) : ∃ C : Chart X, x ∈ range C.map ∧
    ∃ g : affine C.ring ⟶ affine U.ring, C.enter ≫ p = g ≫ U.enter := by
  let V := Chart.above (origin x)
  have hx : x ∈ range V.map := V.image.superset (Chart.above_mem (origin x))
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h
  have hi : applyAt (V.enter ≫ p) a ∈ range (along U.enter) := by
    refine ⟨specMap b,hb.trans ?_⟩
    rw [← ha]
    exact Category.assoc _ _ _
  obtain ⟨d,hd,hm⟩ := (range_iff _ _ _).mp hi
  let C := V.smaller d
  refine ⟨C,⟨extend d ⟨a,hm⟩,?_⟩,restrict _ _ _ hd,?_⟩
  · change specMap (extend d ⟨a,hm⟩) ≫ principal d ≫ V.enter = x
    rw [← Category.assoc,principal_fac]
    exact ha
  exact (Category.assoc _ _ _).trans (restrict_fac _ _ _ hd).symm

namespace Chart

variable (C : Chart X) {W : Type} [TopologicalSpace W] (v : W → Point X)

theorem reads (hv : Continuous v) (h : ∀ w, v w ∈ range C.map) :
    ∃ x : C(W,Character C.ring), ∀ w, C.map (x w) = v w := by
  choose x hx using h
  have hc : Continuous x := C.embedding.isEmbedding.continuous_iff.mpr (by rwa [show C.map ∘ x = v from funext hx])
  exact ⟨⟨x,hc⟩,hx⟩

end Chart
end SharpPeriods.Schemes
