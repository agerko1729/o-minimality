module

public import PeriodGenericCover.Theorem
public import PeriodGenericCover.Intrinsic
public import PeriodGenericCover.LowDegree

@[expose] public section

/-!
# Regular period equations on arbitrary affine covers of singular projective pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair SmoothProj MvPolynomial SharpPeriods.Lattice Descent Horizontal.Principal

variable {n a m : ℕ} {P : AlgebraicChart.Affine n a} (T : Point.Component P)
  (A : Covering m T.K) [∀ i, Algebra.FiniteType T.K (A.ring i)] (k : ℕ)

abbrev connection := Thickening.system (Coframe.parameter T) A k

/-- Principal-open existence for the entire module and graph
definability on the original patch for equations regular there. -/
structure Estimates : Prop where
  geometric : Mixed.Origin (connection T A k)
  principal : ∃ (r : ℕ) (F : Descent.Basis T.K (Homotopy.Cohomology A k) r)
      (q : Boxes.CPoly n) (Z : Point.Equation (Point.away P q) r),
      q ≠ 0 ∧ (Point.away P q).part.Nonempty ∧
        (∀ i j l, Represents T.pol (Z.map i j l) ((connection T A k).matrix F i j l)) ∧
          General.Admissible (Point.away P q) Z.localMatrix
  branch : ∀ (r : ℕ) (Z : Point.Equation P r), Point.Sections (connection T A k) (Z.atPoint T) →
    General.Admissible P Z.localMatrix ∧ GraphsOn P Z.localMatrix 1

theorem estimates (hP : General.Semialgebraic P) (h : Mixed.Origin (connection T A k)) :
    Estimates T A k where
  geometric := h
  principal := Mixed.principal T _ hP h
  branch _ Z w := by
    have e := (Mixed.sections Z T _ h w).admissible hP
    exact ⟨e,e.unrestricted⟩

/-- The quotient charts of the input must represent the indicated
closed schemes. Smoothness is required only of the ambient
projective scheme and of representatives in the support tests. -/
def Claims : Prop :=
  ∀ (n a m k : ℕ) (P : AlgebraicChart.Affine n a) (T : Point.Component P)
    (R ι : Type) [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra T.K R]
    (𝒜 : ℕ → Submodule T.K R) [GradedRing 𝒜] (p : ι → R)
    (V : Member (AlgebraicGeometry.Proj 𝒜)) [AlgebraicGeometry.Smooth (structureMap 𝒜)]
    (U : Opens (AlgebraicGeometry.Proj 𝒜) m)
    (A : Covering m T.K) [∀ i, Algebra.FiniteType T.K (A.ring i)],
    (∀ i, p i ∈ 𝒜 1) → Function.Surjective (aeval p : MvPolynomial ι T.K →ₐ[T.K] R) →
    Covers V U → Realizes (structureMap 𝒜) V U A.singular →
    Eligible (structureMap 𝒜) V k → General.Semialgebraic P → Estimates T A k

theorem verified : Claims := by
  intro n a m k P T R ι _ _ _ _ 𝒜 _ p V _ U A _ u g hc D hV hP
  apply estimates T A k hP
  have h := origin V u g hc A.singular D (Coframe.parameter T) k hV
  exact (FormalComparison.quotient _ _ k A.closed_quotient).mpr h

end SharpPeriods.GenericCover
