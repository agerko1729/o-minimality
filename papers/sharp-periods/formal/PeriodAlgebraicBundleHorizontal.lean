module

public import PeriodAlgebraicBundleHorizontal.Comparison

@[expose] public section

/-! # Horizontal realization of relative Kähler classes on singular algebraic diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHorizontal
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle
variable [Algebra.Smooth ℂ K]
open AlgebraicBundleCoherent (Model)
open AlgebraicBundleWitness (Witness)
open AlgebraicBundleRealization.Coordinates (old)
open Schemes (Away localize)
attribute [local instance] smooth_away
variable {S} (V : Model S k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
theorem domain [IsDomain K] {w : S.H k} {z} (h : Witness D S w z) (i : Fin n) :
    error V D i w (z i) = 0 := by
  have := AlgebraicBundleOrigin.finite S V.E
  obtain ⟨M⟩ := DiagramCover.resolve S (k+2)
  obtain ⟨Z⟩ := exists_patch (DiagramStack.standard S M) k
  exact Z.horizontal le_rfl V D h i

/-- On a smooth base the identity holds at every point, even for a singular diagram. -/
theorem derivative {w : S.H k} {z} (h : Witness D S w z) (i : Fin n) :
    V.flat.apply (D.component i) (V.map D w) = V.map D (z i) := by
  apply sub_eq_zero.mp
  change error V D i w (z i) = 0
  funext j
  by_contra e
  obtain ⟨a,ha,hu⟩ := principal_domain D e
  have := ha
  let H := localized D (incl (Away a) S) h
  exact hu (congrFun ((move_error V D a i w (z i)).symm.trans (domain (V.tensor (Away a)) _ H i)) j)

/-- A single smooth presentation, independent of the input class, computes
the entire kernel by ordinary relative Kähler cohomology on a dense open. -/
theorem detects [IsDomain K] [∀i,Algebra.FiniteType ℂ (S.R i)] {N : ℕ}
    (M : DiagramCover.Resolution S N) (A : DiagramStack.Layout S M) (hk : k+2 ≤ N) :
    ∃ Z : Patch A k, Bijective ((Z.model hk V).map (old D Z.b)) ∧
      ∀w z, V.map D w = V.map D z ↔ Z.lift w = Z.lift z := by
  obtain ⟨Z⟩ := exists_patch A k
  exact ⟨Z,Z.bijective hk V D,Z.same hk V D⟩

structure Claims : Prop where
  derivative : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {G : Diagram.Shape}
    {S : Rings K G} {k n : ℕ} (V : Model S k) (D : Coframe.Coordinates ℂ K (Fin n)) {w : S.H k} {z},
      Witness D S w z → ∀ i, V.flat.apply (D.component i) (V.map D w) = V.map D (z i)
  detects : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] [IsDomain K]
    {G : Diagram.Shape} {S : Rings K G} [∀i,Algebra.FiniteType ℂ (S.R i)] {k n N : ℕ}
    (V : Model S k) (D : Coframe.Coordinates ℂ K (Fin n)) (M : DiagramCover.Resolution S N)
    (A : DiagramStack.Layout S M) (hk : k+2 ≤ N),
    ∃ Z : Patch A k, Bijective ((Z.model hk V).map (old D Z.b)) ∧
      ∀w z, V.map D w = V.map D z ↔ Z.lift w = Z.lift z

theorem verified : Claims where
  derivative V D _ _ h := derivative V D h
  detects V D M A hk := detects V D M A hk
end SharpPeriods.AlgebraicBundleHorizontal
