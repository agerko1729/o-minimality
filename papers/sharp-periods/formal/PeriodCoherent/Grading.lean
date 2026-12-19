module

public import PeriodCoherent.Elimination

@[expose] public section

/-!
# The Koszul differential and the division homotopy preserve the twists
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A : Type*} [CommRing A] [LinearOrder ι] {j : ℕ} (d : Fin j → ℤ) (c : ℤ) (k : ℕ)
  {x : Row ι (Free ι A j)} (hx : x ∈ (twist ι A d).numerators c k)

include hx in
theorem primitive_mem (i : ι) : primitive i k x ∈ (twist ι A d).numerators c k := by
  refine ((twist ι A d).mem_num c k _).mpr fun S => ?_
  rw [primitive,down_apply]
  split
  · exact Submodule.zero_mem _
  · rename_i h
    refine ((twist ι A d).piece _).toAddSubgroup.zsmul_mem ?_ _
    refine (mem_twist _ _ _).mpr fun a => ?_
    have he := (mem_twist _ _ _).mp (hx (insert i S) (Set.mem_univ _)) a
    have hv := divide_mem (Finsupp.single i k) he
    rw [Finsupp.degree_single,show weightAt c k (insert i S) - d a - (k:ℤ) = weightAt c k S - d a by
      unfold weightAt
      rw [card_insert_of_notMem h]
      push_cast
      ring] at hv
    exact hv

variable [Fintype ι]

include hx in
theorem differential_mem : differential (vars ι A) k x ∈ (twist ι A d).numerators c k := by
  refine ((twist ι A d).mem_num c k _).mpr fun S => ?_
  rw [differential,delta_apply]
  refine ((twist ι A d).piece _).sum_mem fun i hi => ?_
  refine ((twist ι A d).piece _).toAddSubgroup.zsmul_mem ?_ _
  have he := (twist ι A d).mul (var_forms i k) (hx (S.erase i) (Set.mem_univ _))
  rw [show (k:ℤ) + weightAt c k (S.erase i) = weightAt c k S by
    unfold weightAt
    rw [← card_erase_add_one hi]
    push_cast
    ring] at he
  exact he

end SharpPeriods.Coherent
