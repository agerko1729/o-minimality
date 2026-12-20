module

public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Rescaling the degree minus two action on the associated graded
-/

noncomputable section

namespace SharpPeriods.AdmissibleOperator

open Set Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable (H : ℤ → Submodule K V) (A B : Module.End K V) (q : K)

def Lowers (d : ℤ) := ∀ k,MapsTo A (H k) (H (k-d))

def Symbol := ∀ k, ∀ x ∈ H k, B x - q • A x ∈ H (k-3)

variable {H A B q} (h : Monotone H) (ha : Lowers H A 2) (s : Symbol H A B q)

theorem Lowers.power {d : ℤ} (u : Lowers H A d) (j : ℕ) : Lowers H (A^j) (d*j) := by
  induction j with
  | zero =>
    intro k v hv
    simpa using hv
  | succ j ih =>
    intro k v hv
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,sub_add_eq_sub_sub,pow_succ']
    exact u _ (ih _ hv)

theorem Symbol.lowers (u : Symbol H A B q) (hm : Monotone H) (v : Lowers H A 2) :
    Lowers H B 2 := by
  intro k x hx
  have t := (H (k-2)).add_mem (hm (by omega) (u k x hx)) ((H _).smul_mem q (v k hx))
  rw [sub_add_cancel] at t
  exact t

include h ha s in
theorem powers (j : ℕ) (k : ℤ) {v : V} (hv : v ∈ H k) :
    (B^j) v - q^j • (A^j) v ∈ H (k-2*j-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := (s.lowers h ha) _ ih
    have b := (H _).smul_mem (q^j) (s _ _ (ha.power j k hv))
    rw [show k-2*(j:ℤ)-1-2=k-2*↑(j+1)-1 by omega] at a
    rw [show k-2*(j:ℤ)-3=k-2*↑(j+1)-1 by omega] at b
    have t := (H _).add_mem a b
    rw [map_sub,map_smul,smul_sub,smul_smul,sub_add_sub_cancel,← pow_succ] at t
    simpa only [pow_succ' B,pow_succ' A,Module.End.mul_apply] using t

end SharpPeriods.AdmissibleOperator
