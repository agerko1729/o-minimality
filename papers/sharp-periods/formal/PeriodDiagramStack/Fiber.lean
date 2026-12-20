module

public import PeriodDiagramStack.Tame

@[expose] public section

/-!
# Tame representatives via the ordinary affine scheme-theoretic fiber
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramStack

open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleBase
open Diagram.System Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (S : Rings K G) (E : S.Presentation) (x : Pt K) (k : ℕ)

variable [∀i, Algebra.FiniteType ℂ (S.R i)]

theorem representative (b : (S.bundle.fiber x).Betti k) :
    ∃ z : (S.bundle.fiber x).cycles k, (S.bundle.fiber x).classOf k z = b ∧ Tame S E x z.val := by
  let _ : Algebra K ℂ := x.toRingHom.toAlgebra
  have : IsScalarTower ℂ K ℂ := IsScalarTower.of_algebraMap_eq (fun z => (x.commutes z).symm)
  let D := tensor ℂ S
  have finite (i) : Algebra.FiniteType ℂ (D.R i) := by
    have : Algebra.FiniteType K (S.R i) := Algebra.FiniteType.of_restrictScalars_finiteType ℂ K (S.R i)
    change Algebra.FiniteType ℂ (entry ℂ S i)
    infer_instance
  let F : D.Presentation := fun i => @AffineRings.affine _ _ _ (finite i)
  exact ready S E x k F (incl ℂ S) (cartesian ℂ S) b

end SharpPeriods.DiagramStack
