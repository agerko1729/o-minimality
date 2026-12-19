module

public import PeriodClosedProjective.Diagram

@[expose] public section

/-!
# Regular Gauss–Manin equations from the schemes and their inclusions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Closed

open scoped BigOperators

open MvPolynomial Koszul AlgebraicGeometry CategoryTheory SharpPeriods.Lattice Descent AlgebraicChart Horizontal.Principal

open scoped Classical
abbrev termsAdd (K : Type) [Field K] {J : Type} (V : J → Type)
    [∀ j, CommRing (V j)] [∀ j, Algebra K (V j)] : AddCommGroup (Coframe.Terms K V) := inferInstance

attribute [local instance] termsAdd Coframe.termsModule

variable {n a r : ℕ} {U : Affine n a} (T : Point.Component U)
  {ι R : Type} [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra T.K R]
  {𝒜 : ℕ → Submodule T.K R} [GradedRing 𝒜] {p : ι → R} {s : ℕ}
  {Y : Fin s → Scheme} (f : ∀ j, Y j ⟶ AlgebraicGeometry.Proj 𝒜) [∀ j, IsClosedImmersion (f j)]
  (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι T.K →ₐ[T.K] R))
  [AlgebraicGeometry.Smooth (structureMap 𝒜)] [∀ j, AlgebraicGeometry.Smooth (f j ≫ structureMap 𝒜)]
  (A : Cartan.Index (Fin s)) (hr : Filtered.Reflexive A) (ho : Filtered.Later A)
  (b : ∀ {i j}, A.below i j → (Y j ⟶ Y i)) (hb : ∀ {i j} (e : A.below i j), b e ≫ f i = f j)

local instance : CharZero T.K := charZero_of_injective_algebraMap (algebraMap ℂ T.K).injective

local instance constants (j : Filtered.Product (Fin s) (Face (Size f u g))) : Algebra ℂ (Rings f u g j) :=
  ((algebraMap T.K (Rings f u g j)).comp (algebraMap ℂ T.K)).toAlgebra

local instance tower (j : Filtered.Product (Fin s) (Face (Size f u g))) : IsScalarTower ℂ T.K (Rings f u g j) :=
  IsScalarTower.of_algebraMap_eq' rfl

theorem complex : (Coframe.algebraic (embedded f u g A hr ho b hb).components.family).Complex :=
  (ordinary f u g A hr ho b hb).complex (Coframe.parameter T)

def connection : Descent.Connection T.D (complex T f u g A hr ho b hb).groups.Cohomology :=
  (ordinary f u g A hr ho b hb).connection (Coframe.parameter T)

theorem connecting :
    Coframe.Connecting (K := ℂ) (complex T f u g A hr ho b hb) (Coframe.parameter T).x (connection T f u g A hr ho b hb) ∧
      Mixed.Origin (connection T f u g A hr ho b hb) :=
  ⟨(ordinary f u g A hr ho b hb).connecting (Coframe.parameter T),intrinsic f u g A hr ho b hb (Coframe.parameter T)⟩

variable (hs : General.Semialgebraic U)

include hs in
/-- The entire system has a regular equation on a nonempty principal
open. The same holds for every differential subquotient. -/
theorem principal {M : Type} [AddCommGroup M] [Module T.K M] (B : Descent.Connection T.D M)
    (q : Gauss.Subquotient (connection T f u g A hr ho b hb) B) :
    ∃ (m : ℕ) (F : Descent.Basis T.K M m) (z : Boxes.CPoly n) (P : Point.Equation (Point.away U z) m),
      z ≠ 0 ∧ (Point.away U z).part.Nonempty ∧
        (∀ i j k, Represents T.pol (P.map i j k) (B.matrix F i j k)) ∧
          General.Admissible (Point.away U z) P.localMatrix :=
  Mixed.principal T B hs (.subquotient q (connecting T f u g A hr ho b hb).2)

include hs in
theorem unrestricted (P : Point.Equation U r)
    (X : Coframe.Reduction (K := ℂ) (Coframe.algebraic (embedded f u g A hr ho b hb).components.family)
      (Coframe.parameter T).x (P.atPoint T)) :
    General.Admissible U P.localMatrix ∧ GraphsOn U P.localMatrix 1 := by
  have h := (Coframe.geometric T (ordinary f u g A hr ho b hb) P (geometric f u g A hr ho b hb T.commutes) X).admissible hs
  exact ⟨h,h.unrestricted⟩

end SharpPeriods.SmoothProj.Closed
