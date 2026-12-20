module

public import PeriodDiagramCover.Cancel
public import PeriodRelativeBettiStack.Ladder

@[expose] public section

/-!
# The ladder of smooth schemes in a simultaneous hypercover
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

abbrev ladder : Ladder G N Space where
  level i := Pair.level (M.obj i).D
  link i j e n h := (horizontal S M i j e).app (n+1) h
  square i j e _ _ t := (horizontal S M i j e).natural _ _ (skip t)

theorem cancels : (ladder S M).Cancel :=
  fun i j n h => DiagramCover.cancel S M i j (n := n+1) h Cycles.Chains.atom

variable (c : Column G) (h : c.2 < N)

abbrev toScheme : (ladder S M).atCol c ⟶ scheme S c.1 := aug S M c.1 (n := c.2+1) h
abbrev toBase : (ladder S M).atCol c ⟶ affine K := toScheme S M c h ≫ param S c.1

variable (i : (shape G N).Node)

abbrev base (i : (shape G N).Node) := (slot G N i).1
abbrev index (i : (shape G N).Node) := (slot G N i).2

abbrev project : (ladder S M).term i ⟶ scheme S (base i) :=
  toScheme S M (slot G N i) (slot_le G N i)
abbrev parameter : (ladder S M).term i ⟶ affine K :=
  toBase S M (slot G N i) (slot_le G N i)

instance : IsAffine ((ladder S M).term i).left :=
  (M.obj (base i)).terms.affine _ (Nat.succ_pos (index i)) (slot_le G N i)

instance : Smooth ((ladder S M).term i).hom :=
  (M.obj (base i)).terms.smooth _ (Nat.succ_pos (index i)) (slot_le G N i)

end SharpPeriods.DiagramStack
