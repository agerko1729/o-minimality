module

public import PeriodDiagramCover.Reach
public import PeriodDiagramCover.Next
public import PeriodRelativeBettiTravel.Layout

@[expose] public section

/-!
# The simultaneous cover of an algebraic diagram respects its base
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramCover

open Schemes
open scoped Schemes
variable {G : Diagram.Shape}
open AlgebraicBundleDiagram Hypercover
variable {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
  [∀ i, Algebra.FiniteType ℂ (S.R i)]

abbrev scheme (i : G.Node) := affine (S.R i)
def arrow (i j) (e : G.Edge i j) : scheme S j ⟶ scheme S i := specMap (S.abs.map i j e)
def param (i : G.Node) : scheme S i ⟶ affine K := specMap (IsScalarTower.toAlgHom ℂ K (S.R i))

abbrev network : Network G where
  X := scheme S
  finite _ := Hyperdescent.Pair.Layout.baseFinite
  step := arrow S

abbrev edge (i j) (e : G.Edge i j) : (network S).family.reach j i :=
  ⟨arrow S i j e, (network S).single e⟩

omit [∀ i, Algebra.FiniteType ℂ (S.R i)] in
theorem arrow_param (i j) (e : G.Edge i j) : arrow S i j e ≫ param S i = param S j := by
  unfold arrow param
  rw [← spec_comp]
  exact congrArg specMap (AlgHom.ext fun b => (S.map i j e).commutes b)

abbrev Resolution (N : ℕ) := Model (network S).family N N

theorem resolve (N : ℕ) : Nonempty (Resolution S N) := exists_cover _ N

end SharpPeriods.DiagramCover
