module

public import PeriodRelativeBettiCoefficients.Denominator
public import PeriodMixedComparison.Cohomology

@[expose] public section

/-!
# The geometric lattice is the image of integral relative cohomology modulo torsion
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Schemes

variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S} (D : GeometricPeriods.Image P)
  (x : Schemes.Point S)

abbrev integralClasses (P : GeometricPeriods.Pair S) (x : Schemes.Point S) :=
  cohom ℤ (P.space.pair x) P.degree
abbrev torsion (P : GeometricPeriods.Pair S) (x : Schemes.Point S) :=
  (Submodule.torsion ℤ (integralClasses P x)).toAddSubgroup

def fromIntegers : integralClasses P x →+ HodgeComparison.Fibre D.M x :=
  (D.identify.toDR x).toLinearMap.toAddMonoidHom.comp (includeClass (P.space.pair x) P.degree)

theorem integral_range : Set.range (fromIntegers D x) = MixedComparison.integral D x := by
  ext v
  change (∃ a, D.identify.toDR x (includeClass (P.space.pair x) P.degree a) = v) ↔
    (D.identify.toDR x).symm v ∈ lattice (P.space.pair x) P.degree
  rw [← image_lattice]
  simp only [← LinearEquiv.eq_symm_apply, Set.mem_range]

theorem integral_kernel : (fromIntegers D x).ker = torsion P x := by
  let _ := finite_fibers P.p P.i (P.degree-1) x
  ext u
  change D.identify.toDR x (includeClass (P.space.pair x) P.degree u) = 0 ↔
    u ∈ Submodule.torsion ℤ (integralClasses P x)
  rw [LinearEquiv.map_eq_zero_iff]
  exact kernel _ _ u

def imageLattice := (fromIntegers D x).range

def moduloTorsion : (integralClasses P x ⧸ torsion P x) ≃+ imageLattice D x :=
  (QuotientAddGroup.quotientAddEquivOfEq (integral_kernel D x).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (fromIntegers D x))

theorem rational_iff (v : HodgeComparison.Fibre D.M x) :
    v ∈ MixedComparison.rational D x ↔ (D.identify.toDR x).symm v ∈
      (Scalar.embedding (P.space.pair x) P.degree).range := by
  let _ := finite_fibers P.p P.i P.degree x
  change (∃ n : ℕ, 0 < n ∧ (D.identify.toDR x).symm (n • v) ∈ lattice (P.space.pair x) P.degree) ↔ _
  rw [values_iff]
  simp only [map_nsmul]

end SharpPeriods.RelativeBetti.Coefficients
