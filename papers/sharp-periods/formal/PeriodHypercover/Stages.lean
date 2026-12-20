module

public import PeriodHypercover.Simplicial

@[expose] public section

/-!
# Smooth affine stages of an augmented hypercover
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Truncated

variable {N k : ℕ} {D : Truncated N} {hk : k ≤ N} {n : ℕ}


structure SmoothTerms (D : Truncated N) : Prop where
  affine : ∀ j, 0 < j → j ≤ N → IsAffine (D.X j).left
  smooth : ∀ j, 0 < j → j ≤ N → Smooth (D.X j).hom

def Through (D : Truncated N) (k : ℕ) : Prop :=
  ∀ j, j < k → ∀ h : j+1 ≤ N, Lifts (D.faces ((Nat.le_succ j).trans h) h)

structure Stage (X : Space) (N k : ℕ) where
  D : Truncated N
  base : X ≅ D.X 0
  terms : D.SmoothTerms
  through : D.Through k

namespace Stage
variable {X : Space} (C : Stage X N k)

theorem bounded [LocallyOfFiniteType X.hom] [CompactSpace X.left] : C.D.Bounded := by
  have : IsIso C.base.inv.left := inferInstance
  constructor
  · intro j hj
    cases j with
    | zero => rw [← C.base.inv.w]; infer_instance
    | succ j => have := C.terms.smooth _ (Nat.succ_pos _) hj; infer_instance
  · intro j hj
    cases j with
    | zero => exact QuasiCompact.compactSpace_of_compactSpace C.base.inv.left
    | succ j => have := C.terms.affine _ (Nat.succ_pos _) hj; infer_instance

def next {A : Space} [IsAffine A.left] [Smooth A.hom] (F : C.D.Boundary hk (k+1) A)
    (h : Lifts F.realize) : Stage X N (k+1) where
  D := F.next
  base := C.base ≪≫ F.incl.iso F.unchanged (Nat.zero_le _) (Nat.zero_le _)
  terms := {
    affine := fun j hj he => by
      have := C.terms.affine j hj he
      exact inferInstanceAs (IsAffine (Boundary.enlarge C.D k A j).left)
    smooth := fun j hj he => by
      have := C.terms.smooth j hj he
      exact inferInstanceAs (Smooth (Boundary.enlarge C.D k A j).hom) }
  through := by
    intro j hj hn
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hj
    · exact F.fills hn h
    · exact F.retains hj.le hn (C.through j hj hn)

theorem covers (C : Stage X N N) : C.D.Covers := fun j h => C.through j h h

end Stage
end Truncated

end SharpPeriods.Hypercover
