module

public import PeriodCech.Matrix

@[expose] public section

/-!
# Augmentation and the distinguished relative vertex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Cube

variable {m : ℕ}

theorem singleton_active (a : Fin m) : Active {a.succ} := ⟨a.succ,by simp,by simp⟩

def single (a : Fin m) : Index m := index {a.succ} (singleton_active a)

@[simp] theorem setAt_single (a : Fin m) : setAt (single a) = {a.succ} := setAt_index _ _
@[simp] theorem level_single (a : Fin m) : level (single a) = 0 := by simp [level]

theorem single_injective : Function.Injective (single : Fin m → Index m) := by
  intro i j h
  simpa using congrArg setAt h

def total (u : Index m → ℂ) := ∑ a : Fin m, u (single a)

def Outside (u : Index m → ℂ) := ∀ i, 0 ∈ setAt i → u i = 0

theorem empty_row (u : Index m → ℂ) : diff (expand u) ∅ = total u := by
  have h : ¬ Active ({0} : Finset (Vertex m)) := by simp [Active]
  unfold diff
  rw [Fin.sum_univ_succ]
  simp [erase,parity,expand,h,singleton_active,total,single]

theorem Outside.expand {u : Index m → ℂ} (h : Outside u) {s : Finset (Vertex m)} (hs : 0 ∈ s) :
    Cech.expand u s = 0 := by
  by_cases he : Active s
  · simp only [Cech.expand,he,dite_true]
    exact h _ (by rwa [setAt_index])
  simp [Cech.expand,he]

theorem Outside.cone_row {u : Index m → ℂ} (h : Outside u) : diff (Cech.expand u) {0} = 0 := by
  refine Finset.sum_eq_zero (fun i _ => ?_)
  simp [erase,h.expand (s := insert i {0}) (by simp)]

theorem Outside.total_matrix {u : Index m → ℂ} (h : Outside u) : total (matrix u) = 0 := by
  have he := square (Cech.expand u) ∅
  change (∑ a, erase a (diff (Cech.expand u)) ∅) = 0 at he
  rw [Fin.sum_univ_succ] at he
  simpa [erase,parity,h.cone_row,total,matrix_eq] using he

end SharpPeriods.Cech
