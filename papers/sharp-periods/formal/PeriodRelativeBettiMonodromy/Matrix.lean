module

public import PeriodRelativeBettiMonodromy.Order
public import PeriodGeometricGlobal.Image
public import PeriodRationalHodge.Fiber

@[expose] public section

/-!
# Rank bounds for the logarithmic monodromy of geometric connections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Matrix Module Polynomial Exponential Hodge

variable {r : ℕ} {M : Mat r}

/-- An integral characteristic polynomial and quasi-unipotence suffice. -/
theorem uniform (h : QuasiUnipotent M) (hi : IntegralMatrix M) :
    (M ^ exponent r - 1)^r = 0 := by
  obtain ⟨T,N,hu,he⟩ := hi
  have ht := (isUnit_iff_isUnit_det _).mp hu
  have hp : M.charpoly = N.charpoly.map (algebraMap ℤ ℂ) := by
    rw [← N.charpoly_map,← mul_one M,← mul_nonsing_inv T ht,← mul_assoc,he,
      charpoly_mul_comm,← mul_assoc,nonsing_inv_mul T ht,one_mul]
  apply power_unipotent
  intro z hz
  have hv : aeval z N.charpoly = 0 := by
    rw [Disc.eigenvalue_iff_root,hp,IsRoot,eval_map,← aeval_def] at hz
    exact hz
  simpa using uniform_power N.charpoly_monic hv (h.eigenvalue hz)

open CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : GeometricPeriods.Image P)
  (Y : DiscTransport D.F M)

include Y in
theorem lattice : IntegralMatrix Mᵀ := by
  let Z := D.identify.cover Y
  exact Z.integral _ ((D.identify.cover_flat Y).parallel
    (fun z h => curve_continuous (Y.analytic z h)) P.lattice.parallel) (P.lattice.full _)

include Y in
theorem uniform_disc (h : QuasiUnipotent M) : (M ^ exponent r - 1)^r = 0 := by
  have ht : QuasiUnipotent Mᵀ := transpose_quasi (M := Mᵀ) (by rwa [transpose_transpose])
  have he := uniform ht (lattice D Y)
  simpa using congrArg Matrix.transpose he

variable (C : Chart D.M) {c : ℝ} (A : CurveTest.Arc C.ring c)
  (B : Disc.LogSolution (A.matrix C.t (C.matrix D.F)) c)

theorem bounded (h : AlgebraicBundle.Rational D.F) : (B.M ^ exponent C.r - 1)^C.r = 0 :=
  uniform_disc D (Arc.transport C D.F A B) (((rational_iff D.F).mp h C).monodromy _ A B)

end SharpPeriods.RelativeBetti.Monodromy
