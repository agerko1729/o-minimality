module

public import PeriodKoszul.Signs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Adding and removing vertices in the augmented Čech complex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset

variable {ι R M : Type*} [LinearOrder ι] [CommRing R] [AddCommGroup M] [Module R M]

abbrev Row (ι M : Type*) := Finset ι → M

variable (R M) in
def up (i : ι) : Row ι M →ₗ[R] Row ι M where
  toFun x S := if i ∈ S then sign S i • x (S.erase i) else 0
  map_add' x y := by funext S; by_cases h : i ∈ S <;> simp [h,smul_add]
  map_smul' c x := by
    funext S
    by_cases h : i ∈ S
    · simp only [h,ite_true,Pi.smul_apply,RingHom.id_apply]
      exact smul_comm _ _ _
    · simp [h]

variable (R M) in
def down (i : ι) : Row ι M →ₗ[R] Row ι M where
  toFun x S := if i ∈ S then 0 else sign S i • x (insert i S)
  map_add' x y := by funext S; by_cases h : i ∈ S <;> simp [h,smul_add]
  map_smul' c x := by
    funext S
    by_cases h : i ∈ S
    · simp [h]
    · simp only [h,ite_false,Pi.smul_apply,RingHom.id_apply]
      exact smul_comm _ _ _

theorem up_apply (i : ι) (x : Row ι M) (S : Finset ι) :
    up R M i x S = if i ∈ S then sign S i • x (S.erase i) else 0 := rfl

theorem down_apply (i : ι) (x : Row ι M) (S : Finset ι) :
    down R M i x S = if i ∈ S then 0 else sign S i • x (insert i S) := rfl

theorem up_up (i : ι) (x : Row ι M) : up R M i (up R M i x) = 0 := by
  funext S
  simp [up_apply]

theorem up_swap {i j : ι} (h : i ≠ j) (x : Row ι M) :
    up R M i (up R M j x) = -up R M j (up R M i x) := by
  funext S
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · have he : (S.erase i).erase j = (S.erase j).erase i := by ext; simp [and_left_comm]
      simp only [Pi.neg_apply,up_apply,ite_eq_left hi,ite_eq_left hj,ite_eq_left (mem_erase.mpr ⟨h.symm,hj⟩),
        ite_eq_left (mem_erase.mpr ⟨h,hi⟩),smul_smul,sign_swap hi hj h,neg_smul,he]
    · simp [up_apply,hi,hj]
  · simp [up_apply,hi]

theorem up_down (i : ι) (x : Row ι M) :
    up R M i (down R M i x) + down R M i (up R M i x) = x := by
  funext S
  by_cases hi : i ∈ S
  · simp [up_apply,down_apply,hi,sign_erase_ge hi le_rfl,smul_smul,sign_self]
  · simp [up_apply,down_apply,hi,smul_smul,sign_self]

theorem up_down_swap {i j : ι} (h : i ≠ j) (x : Row ι M) :
    up R M i (down R M j x) = - down R M j (up R M i x) := by
  funext S
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp [up_apply,down_apply,hi,hj,h.symm]
    · have he : (insert j S).erase i = insert j (S.erase i) := by ext; simp; grind
      have hn : j ∉ S.erase i := fun h' => hj (mem_of_mem_erase h')
      simp only [Pi.neg_apply,up_apply,down_apply,ite_eq_left hi,ite_eq_right hj,ite_eq_right hn,
        ite_eq_left (mem_insert_of_mem hi),smul_smul,sign_cross hi hj h,neg_smul,he]
  · simp [up_apply,down_apply,hi,h]

end SharpPeriods.Koszul
