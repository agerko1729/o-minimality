module

public import PeriodMixedInverseImage.Polarization

@[expose] public section

/-!
# The canonical base change preserves the integral Betti lattice
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

open scoped Schemes
variable {S X Y T : Schemes.Space} [Smooth S.hom] [Smooth T.hom]
    (p : X ⟶ S) (i : Y ⟶ X) (k : ℕ) (u : T ⟶ S) (x : Schemes.Point T)

theorem natural :
    RationalHodge.Agrees (GeometricStrata.lin p i k u x).symm.dualMap
      (RelativeBetti.lattice (Schemes.actual (Schemes.pr₂ p u) (Schemes.pullMap p u i) x) k)
      (RelativeBetti.lattice (Schemes.actual p i (Schemes.along u x)) k) := by
  let a := Schemes.pointIso (Schemes.pr₂ p u) (Schemes.pullMap p u i) x
  let b := (Schemes.geometric p i u).iso x
  let c := Schemes.pointIso p i (Schemes.along u x)
  intro v
  change RelativeBetti.pull k c.hom (RelativeBetti.pull k b.inv (RelativeBetti.pull k a.inv v))∈_ ↔ _
  rw [RelativeBetti.Local.lattice_pull k c.hom inferInstance,RelativeBetti.Local.lattice_pull k b.inv inferInstance,
    RelativeBetti.Local.lattice_pull k a.inv inferInstance]

variable (P : Pair S) {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
  [Smooth (Schemes.affine R).hom] (j : Schemes.affine R ⟶ S)
  (h : RelativeBetti.Geometric.Supports P.p P.i (range j.left))

theorem canonical_integral : Integral (GeometricComparison.compatible P j h) :=
  fun z => natural P.p P.i P.degree j z

end
end SharpPeriods.MixedInverseImage
