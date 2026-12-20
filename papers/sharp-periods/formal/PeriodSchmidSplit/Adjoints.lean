module

public import PeriodSchmidSplit.Shift

@[expose] public section

/-!
# Adjoints of opposite horizontal operators for the positive Hodge metric
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}


variable {n : ℕ} (P : Pieces r n) (D A B : Mat r)

structure System : Prop where
  positive : (D*P.J).PosDef
  self : Adjoint D P.G P.G
  opposite : Adjoint D A (-B)
  forward : P.horizontal A 1
  backward : P.horizontal B (-1)
  relation : bracket A B=A-B+(A-B)

namespace Pieces
abbrev X := P.off A 1
abbrev Y := P.off B (-1)
abbrev R := A-P.X A
abbrev T := P.Y B-B

theorem comm_diagonal {E : Mat r} (h : P.shift E 0) (f : Fin n → ℝ) : P.diagonal f * E=E * P.diagonal f := by
  simp only [diagonal,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,P.commutes h]
end Pieces

namespace System
variable {P D A B} (h : System P D A B)
include h
theorem lower : P.shift (P.Y B) (-1) := (P.split h.backward (.inr rfl)).2
theorem higher : P.shift (P.X A) 1 := (P.split h.forward (.inl rfl)).2
theorem zeroth : P.shift (P.R A) 0 := (P.split h.forward (.inl rfl)).1
theorem opposite_zero : P.shift (P.T B) 0 := by
  have a := (P.split h.backward (.inr rfl)).1
  intro i j v
  rw [show P.T B= -(B-P.Y B) by simp [Pieces.T],P.block_neg,a i j v,neg_zero]

theorem cross : Adjoint D (P.X A) (-P.Y B) := by
  have a := (h.self.mul h.opposite).sub (h.opposite.mul h.self)
  simpa only [Pieces.X,Pieces.Y,Pieces.off,Int.cast_one,Int.cast_neg,one_smul,neg_one_smul,neg_neg,
    bracket,neg_mul,mul_neg,neg_sub_neg] using a

theorem off_adjoint : Adjoint (D*P.J) (P.X A) (P.Y B) := by
  unfold Adjoint
  rw [← mul_assoc,show (P.X A)ᴴ*D=D * (-P.Y B) from h.cross,mul_assoc,neg_mul,P.signed h.lower,neg_neg,mul_assoc]

theorem diag_adjoint : Adjoint (D*P.J) (P.R A) (P.T B) := by
  have a := h.opposite.sub h.cross
  rw [neg_sub_neg] at a
  unfold Adjoint
  rw [← mul_assoc,show (P.R A)ᴴ*D=D*(P.T B) from a,mul_assoc,← P.comm_diagonal h.opposite_zero,mul_assoc]
end System


end SharpPeriods.SchmidSplit
