module

public import PeriodLogarithmicRows.Theorem
public import PeriodMarkedLattice.Strict

@[expose] public section

/-!
# Coordinate spaces and their meromorphic specialization
-/

noncomputable section

namespace SharpPeriods.LogarithmicFlags

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
open LogarithmicRows
open MarkedLattice (band)
open CurveTest.DiscGerm (K O)
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ}



open BoundarySpaces (Realizes)
variable (a : Set (Fin r))

theorem rows {L : Type} [Field L] (X : BoundaryLattice.Sq L r) :
    (band L a).map X.vecMulLinear=Submodule.span L (X.row '' a) := by
  rw [MarkedLattice.support,Submodule.map_span,← image_comp]
  congr 2
  funext i
  change Matrix.vecMul ((Pi.basisFun L (Fin r)) i) X=X.row i
  rw [Pi.basisFun_apply,Matrix.single_one_vecMul]

theorem realizes {X : BoundaryLattice.Sq K r} {Y : ℂ → BoundaryLattice.Sq ℂ r}
    (h : BoundaryLattice.Matches X Y) :
    Realizes ((band K a).map X.vecMulLinear) (fun z => (band ℂ a).map (Y z).vecMulLinear) := by
  refine ⟨a,inferInstance,fun i => X.row i,fun i z => (Y z).row i,fun i j => h i j,?_,?_⟩
  · rw [rows,BoundarySpaces.span,image_eq_range]
  exact .of_forall fun z => by dsimp only;rw [rows,BoundarySpaces.span,image_eq_range]


end SharpPeriods.LogarithmicFlags
