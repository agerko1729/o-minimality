module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Incidence signs on the ordered Čech simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset

variable {ι : Type*} [LinearOrder ι]

/-- The sign for adding or removing the vertex `i`. -/
def sign (S : Finset ι) (i : ι) : ℤ := (-1)^((S.filter (· < i)).card)

theorem sign_self (S : Finset ι) (i : ι) : sign S i * sign S i = 1 := by
  unfold sign
  rw [← mul_pow]
  simp

theorem sign_insert_lt {S : Finset ι} {i j : ι} (hi : i ∉ S) (h : i < j) :
    sign (insert i S) j = - sign S j := by
  have hk : i ∉ S.filter (· < j) := fun hh => hi (mem_filter.mp hh).1
  simp [sign,filter_insert,h,hk,pow_succ]

theorem sign_insert_ge (S : Finset ι) {i j : ι} (h : j ≤ i) :
    sign (insert i S) j = sign S j := by
  simp [sign,filter_insert,not_lt.mpr h]

@[simp] theorem sign_insert (S : Finset ι) (i : ι) : sign (insert i S) i = sign S i :=
  sign_insert_ge S le_rfl

theorem sign_erase_lt {S : Finset ι} {i j : ι} (hi : i ∈ S) (h : i < j) :
    sign (S.erase i) j = - sign S j := by
  have he := sign_insert_lt (S := S.erase i) (notMem_erase _ _) h
  rw [insert_erase hi] at he
  rw [he,neg_neg]

theorem sign_erase_ge {S : Finset ι} {i j : ι} (hi : i ∈ S) (h : j ≤ i) :
    sign (S.erase i) j = sign S j := by
  rw [← sign_insert_ge (S.erase i) h,insert_erase hi]

theorem sign_swap {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) :
    sign S i * sign (S.erase i) j = -(sign S j * sign (S.erase j) i) := by
  rcases lt_or_gt_of_ne h with hl | hl
  · rw [sign_erase_lt hi hl,sign_erase_ge hj hl.le,mul_neg,mul_comm]
  · rw [sign_erase_ge hi hl.le,sign_erase_lt hj hl,mul_neg,neg_neg,mul_comm]

theorem sign_cross {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∉ S) (h : i ≠ j) :
    sign S i * sign (S.erase i) j = -(sign S j * sign (insert j S) i) := by
  rcases lt_or_gt_of_ne h with hl | hl
  · rw [sign_erase_lt hi hl,sign_insert_ge S hl.le,mul_neg,mul_comm]
  · rw [sign_erase_ge hi hl.le,sign_insert_lt hj hl,mul_neg,neg_neg,mul_comm]

end SharpPeriods.Koszul
