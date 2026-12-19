module

public import PeriodCoherent.Division
public import PeriodCoherent.Rows

@[expose] public section

/-!
# Eliminating a principal variable from a polynomial Koszul cocycle
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A : Type*} [CommRing A] {j : ℕ} (i : ι) (k : ℕ)

def divFree : Free ι A j →+ Free ι A j where
  toFun v a := divide (Finsupp.single i k) (v a)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def divRow (x : Row ι (Free ι A j)) : Row ι (Free ι A j) := fun S => divFree i k (x S)

theorem divFree_other {v : ι} (h : i ≠ v) (x : Free ι A j) :
    divFree i k (vars ι A v ^ k • x) = vars ι A v ^ k • divFree i k x :=
  funext fun _ => divide_other h k _

theorem divFree_self (x : Free ι A j) : divFree i k (vars ι A i ^ k • x) = x :=
  funext fun _ => divide_self i k _

variable [LinearOrder ι] (x : Row ι (Free ι A j))

def primitive := down (Poly ι A) (Free ι A j) i (divRow i k x)

theorem primitive_eq : primitive i k x = divRow i k (down (Poly ι A) (Free ι A j) i x) := by
  funext S
  simp only [primitive,divRow,down_apply]
  split <;> simp only [map_zero,map_zsmul]

variable [Fintype ι]

theorem divRow_commutes {S : Finset ι} (h : i ∉ S) :
    differential (vars ι A) k (divRow i k x) S = divFree i k (differential (vars ι A) k x S) := by
  simp only [differential,delta_apply,divRow,map_sum,map_zsmul]
  exact sum_congr rfl fun v hv => congrArg (sign S v • ·)
    (divFree_other i k (ne_of_mem_of_not_mem hv h).symm _).symm

/-- Terms with nonnegative Laurent exponent at the chosen vertex can all be removed. -/
theorem eliminate (hx : differential (vars ι A) k x = 0) (S : Finset ι) (a : Fin j) :
    (x - differential (vars ι A) k (primitive i k x)) S a =
      if i ∈ S then (x S a).modMonomial (Finsupp.single i k) else 0 := by
  let p := fun v => vars ι A v ^ k
  by_cases h : i ∈ S
  · have ht := congrFun (homotopy p (divRow i k x) i) S
    simp only [Pi.add_apply,down_apply,h,ite_true,add_zero,Pi.smul_apply] at ht
    rw [ite_eq_left h]
    change x S a - delta p (down _ _ i (divRow i k x)) S a = _
    rw [ht]
    exact remainder i k (x S a)
  · have ht := homotopy p x i
    change delta p x = 0 at hx
    rw [hx,map_zero,add_zero] at ht
    rw [ite_eq_right h,Pi.sub_apply,Pi.sub_apply,primitive_eq,divRow_commutes _ _ _ h]
    change x S a - (divFree i k (delta p (down _ _ i x) S)) a = 0
    rw [ht,Pi.smul_apply,divFree_self,sub_self]

end SharpPeriods.Coherent
