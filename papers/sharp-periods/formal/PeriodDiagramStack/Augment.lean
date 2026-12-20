module

public import PeriodDiagramStack.Sweep
public import PeriodDiagramStack.Evaluate

@[expose] public section

/-!
# The augmentation identity over every coefficient module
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
variable {V : Type} [AddCommGroup V] (j : (shape G N).Node) (P : ∀ i, (S.R i →ₐ[K] A.R j) → V)

variable [Module ℂ V]

theorem augmented :
    (∑ t, ∑ e, if index t = 0 then
      (shape G N).weight t j e • P (base t) ((A.edge t j e).comp (A.origin t)) else 0) =
      if index j = 0 then ∑ i, ∑ e, G.weight i (base j) e • P i ((A.origin j).comp (S.map i (base j) e)) else 0 := by
  have he := sweep S M (slot G N j) (slot_le G N j) (A.probe j P)
  change (∑ t, ∑ e, if index t = 0 then (shape G N).weight t j e •
    A.probe j P (base t) ((ladder S M).arrow t j e ≫ project S M t) else 0) =
    if index j = 0 then ∑ i, ∑ e, G.weight i (base j) e • A.probe j P i (project S M j ≫ arrow S i (base j) e) else 0 at he
  simpa only [probe_stack,probe_base] using he

end Layout

end SharpPeriods.DiagramStack
