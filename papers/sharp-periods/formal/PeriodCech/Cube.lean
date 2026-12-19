module

public import PeriodCech.Cone
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A contraction of the augmented ordered simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cube

variable {α : Type} [LinearOrder α] [Fintype α]

def diff (u : Row α) (s : Finset α) := ∑ i, erase i u s

theorem erase_sum (i : α) (u : α → Row α) (s : Finset α) :
    erase i (fun t => ∑ j, u j t) s = ∑ j, erase i (u j) s := by
  by_cases h : i ∈ s <;> simp [erase,h,Finset.mul_sum]

theorem cone_sum (i : α) (u : α → Row α) (s : Finset α) :
    cone i (fun t => ∑ j, u j t) s = ∑ j, cone i (u j) s := by
  by_cases h : i ∈ s <;> simp [cone,h,Finset.mul_sum]

theorem square (u : Row α) (s : Finset α) : diff (diff u) s = 0 := by
  change ∑ i, erase i (fun t => ∑ j, erase j u t) s = 0
  simp only [erase_sum]
  let v (i j : α) := erase i (erase j u) s
  have he : ∑ i, ∑ j, v i j = -(∑ i, ∑ j, v i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => erase_erase j i u s))
  change ∑ i, ∑ j, v i j = 0
  linear_combination he / 2

/-- The augmented Boolean complex contracts towards any chosen vertex. -/
theorem contraction (u : Row α) (i : α) (s : Finset α) :
    diff (cone i u) s + cone i (diff u) s = u s := by
  change (∑ j, erase j (cone i u) s) + cone i (fun t => ∑ j, erase j u t) s = u s
  rw [cone_sum,← Finset.sum_add_distrib]
  simp only [erase_cone]
  simp

end Cube
end SharpPeriods.Cech
