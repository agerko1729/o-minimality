module

public import PeriodAnalyticDR.Complex
public import PeriodAnalyticDR.Stalks

@[expose] public section

/-!
# Cohomology vanishes off the leading degree
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

open HomologicalComplex
variable (F)

theorem sequence_eq (k : ℕ) :
    (complex F).sc' (Int.ofNat k) (Int.ofNat k+1) (Int.ofNat k+1+1) = sequence F k := by
  change ShortComplex.mk ((complex F).d _ _) ((complex F).d _ _) _ = _
  simp only [complex_d]
  rfl

theorem exact_pos (k : ℕ) : (complex F).ExactAt (Int.ofNat k + 1) := by
  let j := Int.ofNat k
  have hp : (ComplexShape.up ℤ).prev (j+1) = j := ComplexShape.prev_eq' _ rfl
  have hn : (ComplexShape.up ℤ).next (j+1) = j+1+1 := ComplexShape.next_eq' _ rfl
  apply ((complex F).exactAt_iff' _ _ _ hp hn).2
  rw [sequence_eq]
  exact exact_sequence F k

/-- Degree zero is the only possible nonvanishing cohomological
degree of the unshifted de Rham complex. -/
theorem exact_ne (i : ℤ) (hi : i ≠ 0) : (complex F).ExactAt i := by
  cases i with
  | negSucc n => exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)
  | ofNat n =>
    cases n with
    | zero => exact (hi rfl).elim
    | succ k => exact exact_pos F k

end SharpPeriods.AnalyticDR
