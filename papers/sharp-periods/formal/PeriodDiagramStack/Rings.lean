module

public import PeriodDiagramStack.Layout
public import PeriodRelativeBettiStack.Cancel

@[expose] public section

/-!
# The stack defines a finite diagram of smooth affine complex algebras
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
variable {N : ℕ} (M : Resolution S N)

namespace Layout
variable {S M} (A : Layout S M)
open Cycles.Chains
variable (j l : (shape G N).Node)

def test (g : (ladder S M).term l ⟶ (ladder S M).term j) : Free (A.R j →ₐ[K] A.R l) :=
  if h : Preserves (M := M) g then atom (A.relative g h) else 0

theorem joint (t : (shape G N).Node) (e : (shape G N).Edge j t) (f : (shape G N).Edge t l) :
    A.test j l ((ladder S M).arrow t l f ≫ (ladder S M).arrow j t e) =
      atom ((A.edge t l f).comp (A.edge j t e)) := by
  have h : Preserves (M := M) ((ladder S M).arrow t l f ≫ (ladder S M).arrow j t e) := by
    unfold Preserves
    rw [Category.assoc,arrow_parameter,arrow_parameter]
  rw [test,dite_eq_left h]
  apply congrArg atom
  exact AlgHom.ext fun x => DFunLike.congr_fun
    (A.pull_comp ((ladder S M).arrow j t e) ((ladder S M).arrow t l f)).symm x

/-- The absolute rings are smooth. Each arrow is an algebra
homomorphism over the specified base. -/
abbrev rings : AlgebraicBundleDiagram.Rings K (shape G N) where
  R := A.R
  map := A.edge
  cancel j l := by
    have h := (ladder S M).cancellation (cancels S M) j l (A.test j l)
    simpa only [A.joint] using h

instance : Algebra.Smooth ℂ (A.rings.R j) := A.smooth j

end Layout

end SharpPeriods.DiagramStack
