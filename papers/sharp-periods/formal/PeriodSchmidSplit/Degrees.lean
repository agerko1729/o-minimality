module

public import PeriodSchmidSplit.Normal
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Separating the three Hodge degrees of the commutator of opposite gradings
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}



variable {G X Y R T : Mat r}

theorem badd (A B C : Mat r) : bracket A (B+C)=bracket A B+bracket A C := by
  unfold bracket
  noncomm_ring

theorem bsub (A B C : Mat r) : bracket A (B-C)=bracket A B-bracket A C := by
  unfold bracket
  noncomm_ring

theorem three (x : bracket G X=X) (y : bracket G Y= -Y) (z : bracket G T=0)
    (e : X+Y+T=0) : X=0 ∧ Y=0 ∧ T=0 := by
  have a := congrArg (bracket G) e
  rw [badd,badd,x,y,z,add_zero,show bracket G 0=0 by simp [bracket]] at a
  have q : X=Y := sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  subst Y
  have k : X=0 := by
    ext i j
    have u := congrArg (fun A : Mat r => A i j) (x.symm.trans y)
    change X i j= -X i j at u
    change X i j=0
    linear_combination u / 2
  exact ⟨k,k,by simpa only [k,zero_add] using e⟩

theorem components (x : bracket G X=X) (y : bracket G Y= -Y) (a : bracket G R=0) (b : bracket G T=0)
    (u : bracket (R+X) (Y-T)=((R+X)-(Y-T))+((R+X)-(Y-T))) :
    bracket T X=X+X ∧ bracket R Y= -(Y+Y) ∧ bracket T R+bracket X Y=T+R+(T+R) := by
  let A := bracket T X-(X+X)
  let B := bracket R Y+(Y+Y)
  let C := bracket T R+bracket X Y-(T+R+(T+R))
  have i : bracket G A=A := by
    unfold A
    rw [bsub,badd,jacobi,b,x]
    simp [bracket]
  have j : bracket G B= -B := by
    unfold B
    rw [badd,badd,jacobi,a,y]
    unfold bracket
    noncomm_ring
  have k : bracket G C=0 := by
    simp only [C,bsub,badd,jacobi,x,y,a,b]
    unfold bracket
    noncomm_ring
  have g : A+B+C=0 := by
    have v : A+B+C=bracket (R+X) (Y-T)-(((R+X)-(Y-T))+((R+X)-(Y-T))) := by
      unfold A B C bracket
      noncomm_ring
    rw [v,u,sub_self]
  obtain ⟨q,v,w⟩ := three i j k g
  exact ⟨sub_eq_zero.mp q,eq_neg_of_add_eq_zero_left v,sub_eq_zero.mp w⟩


end SharpPeriods.SchmidSplit
