module

public import PeriodDiagramCover.Projection

@[expose] public section

/-!
# Cancellations of composites lift to every level of the simultaneous resolution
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
variable {N : ℕ} (M : Resolution S N) (i j : G.Node) {n m : ℕ}

variable (hn : n ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
  (p : ((M.obj j).D.X n ⟶ (M.obj i).D.X n) → V)

def test (g : S.R i →ₐ[K] S.R j) : V :=
  let u := specMap (g.restrictScalars ℂ)
  if h : u ∈ (network S).family.reach j i then p ((M.map ⟨u,h⟩).app n hn) else 0

omit [Module ℂ V] in
theorem test_two (t : G.Node) (e : G.Edge i t) (f : G.Edge t j) :
    test S M i j hn p ((S.map t j f).comp (S.map i t e)) =
      p ((horizontal S M t j f).app n hn ≫ (horizontal S M i t e).app n hn) := by
  let w := compose _ (edge S t j f) (edge S i t e)
  have he : specMap (((S.map t j f).comp (S.map i t e)).restrictScalars ℂ) = w.val :=
    spec_comp (S.abs.map t j f) (S.abs.map i t e)
  unfold test
  rw [he]
  refine (dite_eq_left w.prop).trans ?_
  exact congrArg p (M.comp' (edge S t j f) (edge S i t e) n hn)

theorem cancel :
    ∑ t, ∑ e : G.Edge i t, ∑ f : G.Edge t j,
      (G.weight i t e * G.weight t j f) •
        p ((horizontal S M t j f).app n hn ≫ (horizontal S M i t e).app n hn) = 0 := by
  simpa only [test_two] using S.through i j (test S M i j hn p)

end SharpPeriods.DiagramCover
