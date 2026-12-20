module

public import PeriodDiagramStack.Differential
public import PeriodDiagramStack.Seen

@[expose] public section

/-!
# Compatibility of the bottom-row pullback with reduction to relative forms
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

open AlgebraicBundleRelative AlgebraicBundleSheet AlgebraicBundlePeriod
open AlgebraicBundleTruncation.Diagram (reduction node send)
open scoped AffineRings

def absolute (w : S.absolute.E) : A.rings.absolute.E :=
  fun j => if index j = 0 then (morph ((A.origin j).restrictScalars ℂ)).f (w (base j)) else 0

theorem reduced (w : S.absolute.E) :
    (reduction A.rings).f (A.absolute w) = A.lift ((reduction S).f w) := by
  funext j
  rw [AlgebraicBundleTruncation.Diagram.node,lift_apply,absolute,AlgebraicBundleTruncation.Diagram.node]
  split
  · exact funext fun n => project_natural (A.origin j) n (w (base j) n)
  exact map_zero _

variable (E : S.Presentation) (F : A.rings.Presentation) (x : Pt K)
  (j : (shape G N).Node) (n : ℕ) (σ : Cycles.Chains.Simp ((A.rings.bundle.fiber x).X j) n)

theorem regular_map (h : regular A.rings F x (i := j) σ) :
    regular S E x (i := base j) ((A.augment j x).comp σ) := by
  have eq : asSimplex S x ((A.augment j x).comp σ) = (A.character j).comp (asSimplex A.rings x σ) :=
    ContinuousMap.ext fun _ => rfl
  refine ⟨fun t => (A.augment j x (σ t)).prop,?_⟩
  rw [eq]
  exact SmoothDescent.tame_forward (E (base j)) (F j)
    ((A.origin j).restrictScalars ℂ) (σ := asSimplex A.rings x σ) h.2

end Layout

end SharpPeriods.DiagramStack
