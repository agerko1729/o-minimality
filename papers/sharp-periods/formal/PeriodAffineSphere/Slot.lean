module

public import PeriodDeRham.Pullback
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

/-!
# A fixed differential slot and its subalgebra of constants
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Function

variable (K : Type) [CommRing K] {R : Type} [CommRing R] [Algebra K R] {m : ℕ}
  (v : Word R m) (j : Fin m)

def slot : R →+ Omega K R m where
  toFun b := symbol K (update v j b)
  map_zero' := symbol_base K _ j 0 (by simp)
  map_add' := symbol_sum K v j

theorem slot_mul (a b : R) : slot K v j (a*b) = a • slot K v j b + b • slot K v j a :=
  symbol_mul K v j a b

theorem slot_at : slot K v j (v j) = symbol K v := by
  change symbol K (update v j (v j)) = _
  simp

theorem slot_repeat {i : Fin m} (hi : i ≠ j) : slot K v j (v i) = 0 :=
  symbol_equal K _ (i := i) (j := j) (by simp [hi]) hi

theorem slot_scalar (a : K) : slot K v j (algebraMap K R a) = 0 :=
  symbol_base K _ j a (by simp)

theorem slot_one : slot K v j 1 = 0 := by simpa only [map_one] using slot_scalar K v j 1

/-- The elements with zero differential in one fixed slot
form a subalgebra. -/
def constant : Subalgebra K R where
  carrier := {a | slot K v j a = 0}
  mul_mem' ha hb := by
    simp only [mem_ofPred_eq] at ha hb ⊢
    rw [slot_mul,ha,hb,smul_zero,smul_zero,add_zero]
  add_mem' ha hb := by
    simp only [mem_ofPred_eq] at ha hb ⊢
    rw [map_add,ha,hb,add_zero]
  algebraMap_mem' := slot_scalar K v j
end SharpPeriods.AlgSphere
