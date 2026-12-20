module

public import PeriodSchmidSplit.Adjoints

@[expose] public section

/-!
# The commuting invariant and normality of the diagonal action
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}


variable {n : ℕ} {P : Pieces r n} {D A B : Mat r}
namespace System
variable (h : System P D A B)
include h

theorem broken :
    bracket (P.T B) (P.X A)=P.X A+P.X A ∧ bracket (P.R A) (P.Y B)= -(P.Y B+P.Y B) ∧
      bracket (P.T B) (P.R A)+bracket (P.X A) (P.Y B)=P.T B+P.R A+(P.T B+P.R A) := by
  apply components (G:=P.G)
  · simpa only [Int.cast_one,one_smul] using P.shifted h.higher
  · simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using P.shifted h.lower
  · simpa only [Int.cast_zero,zero_smul] using P.shifted h.zeroth
  · simpa only [Int.cast_zero,zero_smul] using P.shifted h.opposite_zero
  simpa only [Pieces.R,Pieces.T,sub_add_cancel,sub_sub_cancel] using h.relation

theorem normal : bracket (P.T B) (P.R A)=0 ∧ bracket (P.R A) (P.X A)=P.X A+P.X A :=
  SchmidSplit.normal h.positive (h.diag_adjoint.flip h.positive.isHermitian) h.off_adjoint h.broken.1 h.broken.2.2

end System

def invariant (P : Pieces r n) (A : Mat r) := P.G+P.G-P.R A

namespace System
variable (h : System P D A B)
include h

theorem commutes : Commute (invariant P A) A ∧ Commute (invariant P A) B := by
  have q (Z : Mat r) : bracket (invariant P A) Z=bracket P.G Z+bracket P.G Z-bracket (P.R A) Z := by
    unfold invariant bracket
    noncomm_ring
  have v : bracket (P.R A) A=P.X A+P.X A := by
    have t := h.normal.2
    rw [show P.X A=A-P.R A by simp [Pieces.R],bsub,show bracket (P.R A) (P.R A)=0 by simp [bracket],sub_zero] at t
    simpa only [Pieces.R,sub_sub_cancel] using t
  have u : bracket (P.R A) B= -(P.Y B+P.Y B) := by
    have t := h.normal.1
    have j : bracket (P.R A) (P.T B)=0 := sub_eq_zero.mpr (sub_eq_zero.mp t).symm
    have m := h.broken.2.1
    rw [show P.Y B=B+P.T B by simp [Pieces.T],badd,j,add_zero] at m
    simpa [Pieces.T] using m
  constructor
  · apply sub_eq_zero.mp
    change bracket (invariant P A) A=0
    rw [q,v]
    simp [Pieces.X,Pieces.off]
  apply sub_eq_zero.mp
  change bracket (invariant P A) B=0
  rw [q,u]
  simp [Pieces.Y,Pieces.off]
end System


end SharpPeriods.SchmidSplit
