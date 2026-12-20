module

public import PeriodLogarithmicRows.Matrix

@[expose] public section

/-!
# The only possible deck matrix and the nilpotent residue
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


namespace Frame
variable (A : Frame P m n)
variable (D : Image P) (C : Chart D.M)
open BoundaryTransport (Tube)
variable {c : ℝ} (G : Tube C.ring c) (Y : Disc.LogSolution (G.matrix C.t (C.matrix D.F)) c)
open BoundaryLattice (Sq)
variable (e : Slots C.r m n)
open RelativeBetti.Monodromy (translate periodic)
open Exponential (turn)
variable (p : MarkedDisc.Parts (A.values D C G.toGerm)) {V : Sq ℂ C.r}
  (h : ∀ w : Half c,A.observed D C G Y e w=step e (p.log w.val)*V)

theorem translate_eq (w : Half c) : A.observed D C G Y e (translate c w)=A.observed D C G Y e w * Y.M := by
  have a := congrArg Subtype.val (periodic c w)
  change Complex.exp (translate c w).val=Complex.exp w.val at a
  rw [observed,observed,a,show (translate c w).val=w.val+turn from rfl,Y.deck _ w.2,mul_assoc]

include h
theorem deck : V*Y.M=step e (turn • p.order)*V := by
  let w : Half c := ⟨(↑(c-1):ℂ),sub_one_lt c⟩
  have t := A.translate_eq D C G Y e w
  have z := (eq_add_of_sub_eq (p.deck w)).trans (add_comm _ _)
  rw [h,h,z,step_add,mul_assoc,mul_assoc] at t
  exact (unit e (p.log w.val)).mul_left_cancel t.symm

theorem difference : V*(Y.M-1)=lower e (turn • p.order)*V := by
  rw [mul_sub,deck A D C G Y e p h,step,add_mul,one_mul,mul_one,add_sub_cancel_left]

theorem square (u : IsUnit V) : (Y.M-1)^2=0 := by
  apply u.mul_left_cancel
  rw [pow_two,← mul_assoc,difference A D C G Y e p h,mul_assoc,difference A D C G Y e p h,
    ← mul_assoc,lower_mul,zero_mul,mul_zero]

theorem residue (u : IsUnit V) : V * BoundaryDisc.residue 2 Y.M=lower e p.order*V := by
  have a := square A D C G Y e p h u
  have t : AdmissibleLog.log 2 (Y.M-1)=Y.M-1 := by
    simp [AdmissibleLog.log,Finset.sum_range_succ,a]
  rw [BoundaryDisc.residue,t,mul_smul_comm,difference A D C G Y e p h,scaled,smul_mul_assoc,
    inv_smul_smul₀ (show turn≠0 from PuncturePeriods.turn_ne)]
end Frame


end SharpPeriods.LogarithmicRows
