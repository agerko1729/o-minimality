module

public import PeriodCech.Cube
public import PeriodCech.Shape

@[expose] public section

/-!
# The Čech matrix and its square
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Cube

variable {m : ℕ}

def expand (u : Index m → ℂ) (s : Finset (Vertex m)) :=
  if h : Active s then u (index s h) else 0

@[simp] theorem expand_eq (u : Index m → ℂ) (i : Index m) : expand u (setAt i) = u i := by
  simp [expand,active]

def matrix (u : Index m → ℂ) (i : Index m) := ∑ j, coefficient i j * u j

theorem sum_active (u : Index m → ℂ) {s : Finset (Vertex m)} (h : Active s) :
    (∑ j, if setAt j = s then u j else 0) = expand u s := by
  have he (j) : setAt j = s ↔ j = index s h :=
    ⟨fun hj => setAt_injective (hj.trans (setAt_index _ _).symm),fun hj => hj ▸ setAt_index _ _⟩
  simp [he,expand,h]

theorem matrix_eq (u : Index m → ℂ) (i : Index m) : matrix u i = diff (expand u) (setAt i) := by
  unfold matrix coefficient diff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : a ∈ setAt i
  · simp [erase,h]
  have ha := (active i).mono (Finset.subset_insert a (setAt i))
  simp only [erase,h,not_false_eq_true,true_and,ite_mul,zero_mul,ite_false]
  rw [← sum_active u ha,Finset.mul_sum]
  simp only [mul_ite,mul_zero]

theorem restrict_diff (u : Row (Vertex m)) (i : Index m) :
    matrix (fun j => u (setAt j)) i = diff u (setAt i) := by
  rw [matrix_eq]
  apply Finset.sum_congr rfl
  intro a _
  have h := (active i).mono (Finset.subset_insert a (setAt i))
  simp only [erase,expand,h,dite_true,setAt_index]

theorem matrix_square (u : Index m → ℂ) (i : Index m) : matrix (matrix u) i = 0 := by
  rw [show matrix u = fun j => diff (expand u) (setAt j) from funext (matrix_eq u),restrict_diff,square]

theorem coefficient_sq (i j : Index m) : ∑ t, coefficient i t * coefficient t j = 0 := by
  let u (t : Index m) : ℂ := if t = j then 1 else 0
  have he (t) : matrix u t = coefficient t j := by simp [matrix,u,mul_ite]
  have hh := matrix_square u i
  change ∑ t, coefficient i t * matrix u t = 0 at hh
  simpa only [he] using hh
end SharpPeriods.Cech
