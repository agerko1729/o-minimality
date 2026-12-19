module

public import PeriodSchemes.Geometry

@[expose] public section

/-!
# An affine intersection diagram exists for every separated finite-type pair over an affine base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open CategoryTheory.Limits

variable {X Y : Space} {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K) (f : Y ⟶ X)

theorem separated [IsSeparated p.left] : IsSeparated X.hom := by
  rw [← p.w]
  infer_instance

theorem compact [QuasiCompact p.left] : CompactSpace X.left :=
  QuasiCompact.compactSpace_of_compactSpace p.left

theorem locallyFinite [Algebra.FiniteType ℂ K] [LocallyOfFiniteType p.left] :
    LocallyOfFiniteType X.hom := by
  have _ : LocallyOfFiniteType (affine K).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap ℂ K))).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  rw [← p.w]
  infer_instance

/-- An arbitrary finite affine open cover is allowed, including
the empty cover of an empty scheme. -/
theorem has_regions [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    [IsAffineHom (pullback.diagonal X.hom)] [IsClosedImmersion f.left] :
    ∃ m, ∃ C : Cover X m, Nonempty (Regions C f) := by
  have _ := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨m,⟨C⟩⟩ := exists_cover X
  exact ⟨m,C,⟨C.regions f⟩⟩

/-- Over an affine base of finite type a separated morphism
of finite type always admits this intersection diagram. -/
theorem finite_type [Algebra.FiniteType ℂ K] [LocallyOfFiniteType p.left] [QuasiCompact p.left]
    [IsSeparated p.left] [IsClosedImmersion f.left] :
    ∃ m, ∃ C : Cover X m, ∃ T : Regions C f, Nonempty (AffineRings.Layout (T.covering p).cochains) := by
  have _ := locallyFinite p
  have _ := compact p
  have _ := separated p
  obtain ⟨m,⟨C⟩⟩ := exists_cover X
  exact ⟨m,C,C.regions f,⟨(C.regions f).layout p⟩⟩
end SharpPeriods.Schemes
