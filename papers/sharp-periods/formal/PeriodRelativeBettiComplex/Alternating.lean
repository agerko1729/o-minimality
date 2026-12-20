module

public import PeriodRelativeBettiComplex.Rows
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Finite alternating sums of graded maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open scoped Classical
open Finset

variable {C D : Complex} {n : ℕ}

def alternating (u : Fin n → Map C D) : Map C D where
  toLinear := ∑ i, sign i.val • (u i).toLinear
  graded h := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((u i).graded h)
  commutes x := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Map.commutes]

theorem alternate (u : Fin n → Map C D) (x : C.V) :
    alternating u x = ∑ i, sign i.val • u i x := by
  simp only [alternating,LinearMap.sum_apply,LinearMap.smul_apply]

theorem alternate_zero (u : Fin 0 → Map C D) (x : C.V) : alternating u x = 0 := by simp [alternate]

theorem alternate_next (u : Fin (n+1) → Map C D) (x : C.V) :
    alternating u x = u 0 x - alternating (fun j => u j.succ) x := by
  rw [alternate,alternate,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,sign_zero,sign_next,one_smul,neg_smul,
    Finset.sum_neg_distrib,sub_eq_add_neg]

theorem alternate_one (u : Fin 1 → Map C D) (x : C.V) : alternating u x = u 0 x := by
  rw [alternate_next,alternate_zero,sub_zero]

theorem alternate_natural {E F : Complex} (a : Map C E) (b : Map D F)
    {u : Fin n → Map C D} {v : Fin n → Map E F} (h : ∀ i x, v i (a x) = b (u i x)) (x : C.V) :
    alternating v (a x) = b (alternating u x) := by
  simp only [alternate,map_sum,map_smul,h]

def copy (C : Complex) (n : ℕ) := alternating (fun _ : Fin n => Map.id C)

theorem copy_next (n : ℕ) (x : C.V) : copy C (n+1) x = x - copy C n x := alternate_next _ _

theorem copy_two (n : ℕ) (x : C.V) : copy C (n+2) x = copy C n x := by
  rw [copy_next,copy_next,sub_sub_cancel]

theorem copy_square (n : ℕ) (x : C.V) : copy C n (copy C (n+1) x) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact alternate_zero _ _
  | one => rw [copy_two 0,show copy C 0 x = 0 from alternate_zero _ _,Map.zero]
  | more n ih _ => rw [copy_two,copy_two (n+1),ih]

abbrev constant (C : Complex) : Rows :=
  ⟨fun _ => C,fun i => copy C (i+1),fun i x => copy_square (i+1) x⟩

end SharpPeriods.Hyperdescent
