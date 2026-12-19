module

public import PeriodSchemePeriods.Input
public import PeriodSchemes.Local

@[expose] public section

/-!
# Local affine base changes and their algebraic intersection diagrams
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-- An affine test scheme mapping to the base. Open charts,
affine intersections and complex points are special cases. -/
structure Patch (S : Space) where
  ring : CommRingCat
  [algebra : Algebra ℂ ring]
  [finiteType : Algebra.FiniteType ℂ ring]
  [nonzero : Nontrivial ring]
  enter : affine ring ⟶ S

attribute [instance] Patch.algebra Patch.finiteType Patch.nonzero

variable {S X Y : Space} (p : X ⟶ S) (f : Y ⟶ X)

namespace Patch

variable (U : Patch S)

abbrev parameter := Point (affine U.ring)
abbrev total := pull p U.enter
abbrev projection := pr₂ p U.enter
abbrev mark := pullMap p U.enter f
def base (t : U.parameter) := along U.enter t

theorem continuous : Continuous U.base := continuous_along _

abbrev map : C(U.parameter,Point S) := ⟨U.base,U.continuous⟩

instance : LocallyOfFiniteType (affine U.ring).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap ℂ U.ring))).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

end Patch

variable (U : Patch S)

/-- One choice of affine intersection diagram on the
family obtained by base change. -/
structure Atlas where
  count : ℕ
  cover : Cover (U.total p) count
  regions : Regions cover (U.mark p f)
  layout : AffineRings.Layout (regions.covering (U.projection p)).cochains

theorem exists_atlas [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left] :
    Nonempty (Atlas p f U) := by
  obtain ⟨m,C,A,⟨E⟩⟩ := local_diagram p f U.enter
  exact ⟨⟨m,C,A,E⟩⟩

namespace Atlas

variable {p f U} (A : Atlas p f U)

abbrev Classes (k : ℕ) := A.regions.Cohomology (U.projection p) k
abbrev coordinates := A.layout.base
abbrev slots := A.coordinates.dim
abbrev bound {k : ℕ} (v : A.Classes k) := A.regions.size (U.projection p) A.layout v

end Atlas
end SharpPeriods.LocalPeriods
