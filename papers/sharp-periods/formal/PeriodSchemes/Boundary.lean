module

public import PeriodSchemes.Coordinates
public import PeriodSchemes.Closed

@[expose] public section

/-!
# The relative subscheme on a principal coordinate chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

variable {R : Type} [CommRing R] [Algebra ℂ R] {X Y : Space}
  {f : Y ⟶ X} {u : affine R ⟶ X} (A : SectionCut f u)

theorem SectionCut.preimage : applyAt u ⁻¹' range (along f) = AffineRings.V A.ideal := by
  rw [← image_univ,A.image,preimage_univ,image_univ]
  change range (Subtype.val ∘ (AffineRings.quotientHomeo A.ideal)) = _
  rw [(AffineRings.quotientHomeo A.ideal).surjective.range_comp,Subtype.range_val]

theorem SectionCut.contains (E : AffineRings.Affine R) (x : Character R) :
    coords E x ∈ values E A.ideal ↔ applyAt u x ∈ range (along f) := by
  rw [coords_mem,← A.preimage]
  rfl

theorem values_sub (E : AffineRings.Affine R) (I : Ideal R) : values E I ⊆ values E ⊥ := by
  rintro _ ⟨x,_,rfl⟩
  exact coords_in E x
end SharpPeriods.Schemes
