module

public import PeriodReducible.Theorem

@[expose] public section

/-!
# Regular equations for the intrinsic systems of singular unions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set MvPolynomial AlgebraicGeometry CategoryTheory SmoothProj SharpPeriods.Lattice Descent AlgebraicChart Horizontal.Principal

variable {n a r : ℕ} {U : Affine n a} (T : Point.Component U)
  {ι R : Type} [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra T.K R]
  {𝒜 : ℕ → Submodule T.K R} [GradedRing 𝒜] {p : ι → R} {W : Member (AlgebraicGeometry.Proj 𝒜)}
  (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι T.K →ₐ[T.K] R))
  [AlgebraicGeometry.Smooth (structureMap 𝒜)] (E : Decomposition (structureMap 𝒜) W) (k : ℕ)

abbrev connection := Thickening.system (Coframe.parameter T) (complex u g E) k

variable (hs : General.Semialgebraic U)

include hs in
theorem principal {M : Type} [AddCommGroup M] [Module T.K M] (B : Descent.Connection T.D M)
    (q : Gauss.Subquotient (connection T u g E k) B) :
    ∃ (m : ℕ) (F : Descent.Basis T.K M m) (z : Boxes.CPoly n) (P : Point.Equation (Point.away U z) m),
      z ≠ 0 ∧ (Point.away U z).part.Nonempty ∧
        (∀ i j l, Represents T.pol (P.map i j l) (B.matrix F i j l)) ∧
          General.Admissible (Point.away U z) P.localMatrix :=
  Mixed.principal T B hs (.subquotient q (geometric (Coframe.parameter T) u g E k))

include hs in
/-- A regular system spanned by independent classes in the intrinsic
cohomology obeys the horizontal graph theorem on the entire patch. -/
theorem unrestricted (P : Point.Equation U r) (Z : Point.Sections (connection T u g E k) (P.atPoint T)) :
    General.Admissible U P.localMatrix ∧ GraphsOn U P.localMatrix 1 := by
  have h := (Mixed.sections P T _ (geometric (Coframe.parameter T) u g E k) Z).admissible hs
  exact ⟨h,h.unrestricted⟩

end SharpPeriods.Reducible
