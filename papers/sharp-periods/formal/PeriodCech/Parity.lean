module

public import PeriodDiagram.Total

@[expose] public section

/-!
# Signs of ordered deletions from a finite index set
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cube

variable {α : Type} [LinearOrder α] {s : Finset α} {i j : α}

def swapSign (i j : α) : ℂ := if i < j then -1 else 1
def parity (s : Finset α) (i : α) := ∏ j ∈ s, swapSign j i

theorem swap_ne (h : i ≠ j) : swapSign i j = -swapSign j i := by
  rcases lt_or_gt_of_ne h with h|h <;> simp [swapSign,h,not_lt.mpr h.le]

@[simp] theorem swap_self (i : α) : swapSign i i = 1 := by simp [swapSign]

@[simp] theorem swap_sq (i j : α) : swapSign i j * swapSign i j = 1 := by
  by_cases h : i < j <;> simp [swapSign,h]

@[simp] theorem parity_sq (s : Finset α) (i : α) : parity s i * parity s i = 1 := by
  rw [parity,← Finset.prod_mul_distrib]
  simp

theorem parity_insert (h : j ∉ s) (i : α) : parity (insert j s) i = swapSign j i * parity s i :=
  Finset.prod_insert h

@[simp] theorem parity_self (s : Finset α) (i : α) : parity (insert i s) i = parity s i := by
  by_cases h : i ∈ s
  · rw [Finset.insert_eq_of_mem h]
  rw [parity_insert h,swap_self,one_mul]

@[simp] theorem parity_erase (s : Finset α) (i : α) : parity (s.erase i) i = parity s i := by
  by_cases h : i ∈ s
  · rw [← parity_self (s.erase i) i,Finset.insert_erase h]
  rw [Finset.erase_eq_of_notMem h]

theorem parity_off (h : j ∈ s) (i : α) : parity (s.erase j) i = swapSign j i * parity s i := by
  conv_rhs => rw [← Finset.insert_erase h,parity_insert (Finset.notMem_erase _ _)]
  rw [← mul_assoc,swap_sq,one_mul]

end Cube
end SharpPeriods.Cech
