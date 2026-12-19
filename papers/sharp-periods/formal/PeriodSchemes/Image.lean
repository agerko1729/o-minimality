module

public import PeriodSchemes.Closed

@[expose] public section

/-!
# Relative closed subsets and closed point images
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

variable {X Y : Space} (f : X ⟶ Y)
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]

theorem origin_closed (x : Point Y) : IsClosed {origin x} := (closedPoints Y x).2

theorem points_image (hi : Function.Injective f.left) :
    range (along f) = origin ⁻¹' range f.left := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨_,rfl⟩
  rintro ⟨z,hz⟩
  have he : f.left ⁻¹' {origin y} = {z} := by
    ext x
    rw [← hz]
    exact hi.eq_iff
  have hc : IsClosed {z} := he ▸ (origin_closed y).preimage f.left.continuous
  obtain ⟨x,hx⟩ := (closedPoints X).surjective ⟨z,hc⟩
  have hp : origin x = z := congrArg Subtype.val hx
  exact ⟨x,origin_injective ((congrArg f.left hp).trans hz)⟩

theorem closed_image [IsClosedImmersion f.left] :
    range (along f) = origin ⁻¹' range f.left := points_image f f.left.isClosedEmbedding.injective
end SharpPeriods.Schemes
