module

public import PeriodPureHyperelliptic.Branch

@[expose] public section

/-! # The reciprocal polynomial X^(2g+2) + 1 in every genus -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open PureCurve
open PureDouble LaurentPolynomial

abbrev order (g : ℕ) := 2*(g+1)
def poly (g : ℕ) : P := Polynomial.X ^ order g + 1

open Polynomial

theorem poly_deriv (g : ℕ) : PureCurve.dx (poly g) =
    (2*(g+1):ℕ) * (X : P) ^ (2*g+1) := by
  change derivative (X ^ order g + 1) = _
  rw [map_add,derivative_one,add_zero,derivative_X_pow,
    show order g - 1 = 2*g+1 by unfold order;omega,map_natCast]

def br (g : ℕ) : Branch (poly g) affine where
  half := (↑(g+1):P) * X ^ (2*g+1)
  a := 1
  b := -X * Polynomial.C ((↑(g+1):ℂ)⁻¹)
  deriv := by
    change _ = PureCurve.dx _
    rw [poly_deriv,Nat.cast_mul,Nat.cast_ofNat];ring
  bezout := by
    have h : (↑(g+1):ℂ) ≠ 0 := by exact_mod_cast (by omega : g+1 ≠ 0)
    have t : Polynomial.C ((↑(g+1):ℂ)⁻¹) * (g+1:ℕ) = 1 := by
      rw [←map_natCast Polynomial.C,←map_mul,inv_mul_cancel₀ h,map_one]
    rw [poly,show order g = (2*g+1)+1 by unfold order;omega,pow_succ]
    linear_combination -(X^(2*g+1)*X)*t

theorem reciprocal (g : ℕ) : T (-((g:ℤ)+1)) * T (-((g:ℤ)+1)) * incl (poly g) = PureCurve.reverse (poly g) := by
  have h : -((g:ℤ)+1) + -((g:ℤ)+1) = -(order g:ℤ) := by unfold order;omega
  rw [poly,map_add,map_add,map_pow,map_pow,incl_X,reverse_X,map_one,map_one,T_pow,T_pow,mul_one,
    mul_neg_one,←T_add,h,mul_add,←T_add,neg_add_cancel,T_zero,mul_one,add_comm]

def exampleCurve (g : ℕ) : Data g := ⟨poly g,br g,reciprocal g⟩

end SharpPeriods.PureHyperelliptic
