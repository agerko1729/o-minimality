module

public import PeriodDiagramStack.Period
public import PeriodRelativeBettiStack.Transport

@[expose] public section

/-!
# Smoothing any finite algebraic diagram preserves its fiber periods and stratified transport
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramStack

open Schemes
open scoped Schemes
variable {G : Diagram.Shape}
open AlgebraicBundleDiagram DiagramCover Hyperdescent Hyperdescent.Stack
variable {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
  [∀ i, Algebra.FiniteType ℂ (S.R i)]
open AlgebraicBundleTransport AlgebraicBundlePeriod AlgebraicBundleSheet
open scoped AffineRings
variable (E : S.Presentation) [Algebra.FiniteType ℂ K]

/-- On every fiber, including those above the complement of the generic
open, the bottom-row algebraic class has exactly the given period. -/
theorem agrees {N : ℕ} (M : Resolution S N) (A : Layout S M) (F : A.rings.Presentation)
    {k : ℕ} (hk : k+2 ≤ N) (x : Pt K) (w : S.H k) (u : Cycle A.rings k x) :
    period A.rings F x k (A.cohomology k w) u = period S E x k w (A.linear hk x u) :=
  A.period_eq E F x k (A.computes hk x) w u

/-- A generic comparison with smooth absolute terms for every cocycle.
The hypercover and generic open depend only on the diagram and degree. -/
theorem origin [IsDomain K] {k : ℕ} (w : S.H k) : Nonempty (AlgebraicBundleOrigin.Origin S E w) := by
  obtain ⟨M⟩ := resolve S (k+2)
  let A := standard S M
  let F : A.rings.Presentation := fun i => AffineRings.affine (A.rings.R i)
  obtain ⟨q,hq,h⟩ := A.generic
  exact ⟨{
    b := q, ne := hq, shape := shape G (k+2), T := A.rings, F := F, u := A.cohomology k w,
    L := A.linear le_rfl,
    along := fun γ hγ a c he => (h k le_rfl _ _ γ hγ a c).mpr he,
    pairs := fun x _ u => agrees S E M A F le_rfl x w u }⟩

structure Claims : Prop where
  periods : ∀ {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
    [∀ i, Algebra.FiniteType ℂ (S.R i)] (E : S.Presentation) [Algebra.FiniteType ℂ K]
    {N : ℕ} (M : Resolution S N) (A : Layout S M) (F : A.rings.Presentation)
    {k : ℕ} (hk : k+2 ≤ N) (x : Pt K) (w : S.H k) (u : Cycle A.rings k x),
    period A.rings F x k (A.cohomology k w) u = period S E x k w (A.linear hk x u)
  origin : ∀ {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
    [∀ i, Algebra.FiniteType ℂ (S.R i)] (E : S.Presentation) [Algebra.FiniteType ℂ K]
    [IsDomain K] {k : ℕ} (w : S.H k), Nonempty (AlgebraicBundleOrigin.Origin S E w)

theorem verified : Claims := ⟨@agrees,@origin⟩

end SharpPeriods.DiagramStack
