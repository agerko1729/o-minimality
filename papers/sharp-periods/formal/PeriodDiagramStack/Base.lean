module

public import PeriodDiagramStack.Ladder

@[expose] public section

/-!
# Every simplicial face and diagram arrow is a morphism over the base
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

variable (c b : Column G) (hc : c.2 < N) (hb : b.2 < N) (e : Column.Edge G c b)

theorem at_base :
    (ladder S M).atEdge c b hb e ≫ toBase S M c hc = toBase S M b hb := by
  obtain ⟨i,n⟩ := c
  obtain ⟨j,m⟩ := b
  rcases Column.cases' G e with eq | ⟨eq,he⟩
  · change m = n at eq
    subst m
    obtain ⟨u,rfl⟩ := (Column.same G i j n).surjective e
    rw [Ladder.atEdge_same]
    exact square_base S M i j u (n := n+1) hb
  change j = i at eq
  change m = n+1 at he
  subst j
  subst m
  obtain ⟨u,rfl⟩ := (Column.next G i n).surjective e
  rw [Ladder.atEdge_next]
  exact face_base S M i hc hb (skip u)

theorem arrow_parameter (i j : (shape G N).Node) (f : (shape G N).Edge i j) :
    (ladder S M).arrow i j f ≫ parameter S M i = parameter S M j :=
  at_base S M _ _ _ _ f

end SharpPeriods.DiagramStack
