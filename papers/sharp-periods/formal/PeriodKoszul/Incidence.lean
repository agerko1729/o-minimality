module

public import PeriodKoszul.Complex
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# The incidence matrix of the ordered simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Finset

variable {ι : Type*} [LinearOrder ι]

def incidence (S T : Finset ι) : ℤ := ∑ i ∈ S, if S.erase i = T then sign S i else 0

theorem incidence_face {S T : Finset ι} (h : incidence S T ≠ 0) : ∃ i ∈ S, S.erase i = T := by
  by_contra! hn
  exact h (sum_eq_zero fun i hi => ite_eq_right (hn i hi))

theorem incidence_lower {S T : Finset ι} (h : incidence S T ≠ 0) : T ⊆ S ∧ T.card + 1 = S.card := by
  obtain ⟨i,hi,rfl⟩ := incidence_face h
  exact ⟨erase_subset _ _,card_erase_add_one hi⟩

variable [Fintype ι]

theorem incidence_sum {V : Type*} [AddCommGroup V] (S : Finset ι) (y : Finset ι → V) :
    ∑ T, incidence S T • y T = ∑ i ∈ S, sign S i • y (S.erase i) := by
  simp only [incidence,sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp

theorem incidence_single (T : Finset ι) :
    delta (fun _ : ι => (1 : ℤ)) (fun U => if U = T then (1 : ℤ) else 0) =
      fun S => incidence S T := by
  funext S
  rw [delta_apply]
  simp [incidence]

theorem incidence_square (S T : Finset ι) : ∑ U, incidence S U * incidence U T = 0 := by
  have he := congrFun (square (fun _ : ι => (1 : ℤ)) (fun U => if U = T then (1 : ℤ) else 0)) S
  rw [incidence_single,delta_apply] at he
  change ∑ U, incidence S U • incidence U T = 0
  rw [incidence_sum]
  simpa only [Pi.zero_apply,one_smul] using he

/-- Nonempty sets of indices give the usual unaugmented Čech complex. -/
abbrev Face (ι : Type*) := {S : Finset ι // S ≠ ∅}

theorem sum_faces {V : Type*} [AddCommMonoid V] (x : Finset ι → V) (h : x ∅ = 0) :
    ∑ S : Face ι, x S.val = ∑ S, x S := by
  rw [← sum_subtype (univ.erase ∅) (by simp) x,← sum_erase_add univ _ (mem_univ ∅),h,add_zero]

theorem face_square (S T : Face ι) :
    ∑ U : Face ι, incidence S.val U.val * incidence U.val T.val = 0 := by
  rw [sum_faces (fun U => incidence S.val U * incidence U T.val) (by simp [incidence]),
    incidence_square]

end SharpPeriods.Koszul
