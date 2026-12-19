module

public import PeriodSheaves.Extension
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

/-!
# Coordinate ratios in the ordinary localization of a homogeneous coordinate ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι R : Type*} [CommRing R] (p : ι → R) (S : Face ι)

abbrev Loc := Localization.Away (prodAt p S.val)
abbrev incl := algebraMap R (Loc p S)
abbrev coord (i : ι) := incl p S (p i)

theorem unit {i : ι} (h : i ∈ S.val) : IsUnit (coord p S i) :=
  IsLocalization.Away.isUnit_of_dvd (prodAt p S.val) (Finset.dvd_prod_of_mem p h)

/-- The ratio is well-defined even when the ambient ring has zero divisors. -/
def ratio (i j : ι) (h : j ∈ S.val) : Loc p S :=
  coord p S i * ↑((unit p S h).unit⁻¹)

theorem clear (i j : ι) (h : j ∈ S.val) : ratio p S i j h * coord p S j = coord p S i := by
  rw [ratio,mul_assoc]
  change coord p S i * (↑((unit p S h).unit⁻¹) * (unit p S h).unit.val) = _
  simp

theorem self (i : ι) (h : i ∈ S.val) : ratio p S i i h = 1 := by
  apply (unit p S h).mul_right_cancel
  rw [clear,one_mul]

theorem cross (i j l : ι) (hj : j ∈ S.val) (hl : l ∈ S.val) :
    ratio p S i j hj * ratio p S j l hl = ratio p S i l hl := by
  apply (unit p S hl).mul_right_cancel
  rw [mul_assoc,clear,clear,clear]

def generators : Set (Loc p S) := {x | ∃ i j h, ratio p S i j h = x}

end SharpPeriods.Proj
