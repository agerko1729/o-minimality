module

public import PeriodDiagramStack.Forms

@[expose] public section

/-!
# The bottom-row pullback commutes with both differentials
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

open AlgebraicBundleRelative
variable (v : S.rel.E) (j : (shape G N).Node)

theorem horizontal : A.rings.block.h (A.lift v) j = A.lift (S.block.h v) j := by
  rw [Block.horiz,lift_apply]
  refine Eq.trans ?_ ((@augmented G K _ _ S _ N M A _ (total K (A.R j)).add j (A.entry v j) (total K (A.R j)).scalar).trans ?_)
  · exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => A.stack_entry v j t e
  split
  · rw [Block.horiz]
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    exact congrArg (_ • ·) (funext fun n => DeRham.pull_comp (S.map i (base j) e) n (A.origin j) _)
  rfl

def chain : AlgebraicBundleLine.Map S.rel A.rings.rel where
  f := A.lift
  chain v := by
    change A.rings.block.d (A.lift v) + A.rings.block.h (A.lift v) = A.lift (S.block.d v + S.block.h v)
    rw [map_add]
    exact congrArg₂ (· + ·) (funext (A.vertical v)) (funext (A.horizontal v))

theorem degree : S.grade.Preserves A.rings.grade A.chain := by
  intro k v
  change A.rings.grade.part k (A.lift v) = A.lift (S.grade.part k v)
  funext j n
  rw [Rings.part,lift_apply,lift_apply]
  by_cases h : index j = 0
  · have he : (shape G N).level j = G.level (base j) := Nat.add_eq_left.mpr h
    rw [ite_eq_left h,ite_eq_left h,he]
    change _ = DeRham.pull (A.origin j) n (S.grade.part k v (base j) n)
    rw [Rings.part]
    split <;> rfl
  rw [ite_eq_right h,ite_eq_right h]
  split <;> rfl

def cohomology (k : ℕ) : S.H k →ₗ[ℂ] A.rings.H k := A.degree.map k

end Layout

end SharpPeriods.DiagramStack
