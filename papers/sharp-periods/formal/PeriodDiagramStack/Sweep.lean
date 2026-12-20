module

public import PeriodDiagramStack.Base
public import PeriodRelativeBettiStack.Edges

@[expose] public section

/-!
# A weighted sum on the stack descends along the augmentation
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
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (b : Column G) (hb : b.2 < N) (F : ∀ i, ((ladder S M).atCol b ⟶ scheme S i) → V)

def weight (c : Column G) (hc : c.2 < N) (e : Column.Edge G c b) : V :=
  if c.2 = 0 then Column.weight G c b e • F c.1 ((ladder S M).atEdge c b hb e ≫ toScheme S M c hc) else 0

theorem sweep :
    ∑ p, ∑ e, weight S M b hb F (slot G N p) (slot_le G N p) e =
      if b.2 = 0 then ∑ i, ∑ e, G.weight i b.1 e • F i (toScheme S M b hb ≫ arrow S i b.1 e) else 0 := by
  obtain ⟨j,n⟩ := b
  cases n with
  | zero =>
    rw [incoming_zero j hb]
    simp only [weight,Column.weight_same,Ladder.atEdge_same,ite_true]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    exact congrArg (fun a => G.weight i j e • F i a) (square_aug S M i j e (n := 1) hb)
  | succ n =>
    rw [incoming_next j n hb]
    simp only [weight,Nat.succ_ne_zero,ite_false,Finset.sum_const_zero,zero_add,Column.weight_next,Ladder.atEdge_next]
    cases n with
    | succ m => simp only [Nat.succ_ne_zero,ite_false,Finset.sum_const_zero]
    | zero =>
      have h (e : Fin 2) :
          ((ladder S M).level j).face 0 hb e ≫ toScheme S M (j,0) (by omega) = toScheme S M (j,1) hb :=
        face_aug S M j _ hb (skip e)
      simp only [ite_true,h]
      simp [sign]

end SharpPeriods.DiagramStack
