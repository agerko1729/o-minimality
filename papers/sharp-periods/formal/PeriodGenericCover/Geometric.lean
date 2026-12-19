module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import PeriodGenericCover.Projective
public import PeriodGenericCover.Independence

@[expose] public section

/-!
# Geometric origin for arbitrary affine presentations of a singular projective pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair SmoothProj MvPolynomial

variable {K : Type} [Field K] {R ι : Type} [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra K R]
  {𝒜 : ℕ → Submodule K R} [GradedRing 𝒜] {p : ι → R} (V : Member (AlgebraicGeometry.Proj 𝒜))
  (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))
  [AlgebraicGeometry.Smooth (structureMap 𝒜)] [Algebra ℂ K] {l n d : ℕ}
  (E : Independent (structureMap 𝒜) d V)
  {U : Opens (AlgebraicGeometry.Proj 𝒜) l} (ha : Affine U) (hc : Covers V U)
  (B : Covering l K) [∀ i, Algebra.FiniteType K (B.ring i)]
  (D : Realizes (structureMap 𝒜) V U B) (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ)

include ha hc D in
theorem identify : Horizontal (Independent.complex u g E) B k :=
  comparison (A := Independent.complex u g E) (projective V (Proj.standard K p 𝒜 u g) (Independent.common u g E)) D
    (affine (Proj.standard K p 𝒜 u g) _) ha (covers V _ u g) hc k

include u g E ha hc D in
/-- The chosen cover need have no standard smooth charts. -/
theorem geometric (hk : k ≤ d) : Mixed.Origin (Thickening.system Q B k) :=
  ((identify V u g E ha hc B D k).origin Q).mp (Independent.geometric u g E Q k hk)

include u g E ha hc D in
/-- Computation in any finite-type ambient algebras giving the same
affine coordinate rings by quotient. -/
theorem presented (A : Covering l K) [∀ i, Algebra.FiniteType K (A.ring i)]
    (π : Embeddings.Hom A B) (hπ : π.Closed) (hk : k ≤ d) :
    Mixed.Origin (Thickening.system Q A k) :=
  (FormalComparison.quotient Q π k hπ).mpr (geometric V u g E ha hc B D Q k hk)

end SharpPeriods.GenericCover
