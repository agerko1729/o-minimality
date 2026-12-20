module

public import PeriodDiagramCover.Cancel

@[expose] public section

/-!
# Simultaneous smooth affine hypercovers of all finite algebraic diagrams
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramCover

open Schemes
open scoped Schemes
variable {G : Diagram.Shape}
open AlgebraicBundleDiagram Hypercover

structure Claims : Prop where
  finite : ∀ {I : Type} [Finite I] (F : Family I) (N : ℕ), Nonempty (Model F N N)
  algebraic : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
    [∀ i,Algebra.FiniteType ℂ (B.R i)] (N : ℕ), Nonempty (Resolution B N)
  relations : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
    [∀ i,Algebra.FiniteType ℂ (B.R i)] {N : ℕ} (M : Resolution B N) (i j : G.Node)
    {n : ℕ} (hn : n ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (p : ((M.obj j).D.X n ⟶ (M.obj i).D.X n) → V),
    ∑ t, ∑ e : G.Edge i t, ∑ f : G.Edge t j, (G.weight i t e * G.weight t j f) •
      p ((horizontal B M t j f).app n hn ≫ (horizontal B M i t e).app n hn) = 0

theorem verified : Claims where
  finite F N := exists_cover F N
  algebraic B _ N := resolve B N
  relations B _ _ M i j _ h _ _ _ p := cancel B M i j h p

end SharpPeriods.DiagramCover
