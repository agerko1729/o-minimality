module

public import PeriodPureHyperHodge.Criterion

@[expose] public section

/-! # Upper-half-plane rotations in two families of projective curves -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperHodge
open PureCurve PureDouble PureHyperelliptic

def angle (n k : ℕ) : ℝ := ((k:ℝ)/n)*Real.pi
def ζ (n : ℕ) : ℂˣ := Units.mk0 (Complex.exp ((angle n 1 : ℂ)*Complex.I)) (Complex.exp_ne_zero _)

theorem unit_pow (n k : ℕ) : (ζ n:ℂ)^k = Complex.exp ((angle n k:ℂ)*Complex.I) := by
  rw [ζ,Units.val_mk0,←Complex.exp_nat_mul]
  congr 1;unfold angle;push_cast;ring

theorem full_turn {n : ℕ} (a : 0<n) : (ζ n:ℂ)^(2*n)=1 := by
  have h : angle n (2*n) = 2*Real.pi := by
    rw [angle,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr a.ne')]
  rw [unit_pow,h,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]

theorem upper_turn {n k : ℕ} (a : 0<k) (b : k<n) : 0 < ((ζ n:ℂ)^k).im := by
  have u : 0<(k:ℝ) := Nat.cast_pos.mpr a
  have v : (k:ℝ) < n := Nat.cast_lt.mpr b
  have c : 0<angle n k := mul_pos (div_pos u (u.trans v)) Real.pi_pos
  have d : angle n k < Real.pi :=
    (mul_lt_mul_of_pos_right ((div_lt_one (u.trans v)).mpr v) Real.pi_pos).trans_eq (one_mul _)
  rw [unit_pow,Complex.exp_im]
  apply mul_pos (Real.exp_pos _)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,zero_mul,add_zero]
  exact Real.sin_pos_of_pos_of_lt_pi c d

def rotation (g : ℕ) : Rotation (exampleCurve g) where
  z := ζ (g+1)
  a := 1
  relation := by
    change cP 1 * cP 1 * poly g = scale _ (poly g)
    rw [map_one,one_mul,one_mul,poly,map_add,map_one,map_pow,variable_scale,mul_pow,
      ←map_pow,full_turn (by omega),map_one,one_mul]

theorem spectrum (g : ℕ) : (rotation g).Spectrum (order g) := by
  refine ⟨by unfold order;omega, fun i h => ?_⟩
  have t : (rotation g).character i = (ζ (g+1):ℂ)^(i+1) := div_one _
  rw [t,←pow_mul,Nat.mul_comm,pow_mul,full_turn (by omega),one_pow]
  exact ⟨rfl,upper_turn (by omega) (by omega)⟩


namespace Odd
open Polynomial

def p (g : ℕ) : P := X ^ (2*g+1) + X
def rate (g : ℕ) : P := (↑(2*g+1):P) * X ^ (2*g) + 1

theorem deriv (g : ℕ) : PureCurve.dx (p g) = rate g := by
  change derivative (X ^ (2*g+1) + X) = _
  rw [map_add,derivative_X,derivative_X_pow,Nat.add_sub_cancel,map_natCast];rfl

def half (g : ℕ) := C (1/2:ℂ) * rate g

theorem doubled (g : ℕ) : half g + half g = rate g := by
  rw [half,←add_mul,←map_add,show (1/2:ℂ)+1/2=1 by norm_num,map_one,one_mul]

def multiplier (g : ℕ) : P := C ((↑(2*g):ℂ)⁻¹) * (↑(2*g+1):P) * X^(2*g-1)

theorem inverse (g : ℕ) (hg : 0<g) : multiplier g * ((↑(2*g+1):P)*p g - X*rate g) = rate g - 1 := by
  have t : C ((↑(2*g):ℂ)⁻¹) * (↑(2*g):P) = 1 := by
    rw [←map_natCast C,←map_mul,inv_mul_cancel₀ (by exact_mod_cast (by omega : 2*g≠0)),map_one]
  have a : (↑(2*g+1):P)*p g - X*rate g = (↑(2*g):P)*X := by
    rw [p,rate,pow_succ,Nat.cast_add,Nat.cast_one];ring
  have b : (X:P)^(2*g-1)*X = X^(2*g) := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [a,multiplier,rate,add_sub_cancel_right]
  calc
    _ = C ((↑(2*g):ℂ)⁻¹) * (↑(2*g):P) * (↑(2*g+1):P) * (X^(2*g-1)*X) := by ring
    _ = _ := by rw [t,b,one_mul]

def branch (g : ℕ) (hg : 0<g) : Branch (p g) affine where
  half := half g
  a := -multiplier g * (↑(2*g+1):P)
  b := 2 * (1+multiplier g * X)
  deriv := (doubled g).trans (deriv g).symm
  bezout := by linear_combination (1+multiplier g*X)*(doubled g) - inverse g hg

open LaurentPolynomial in
theorem reciprocal (g : ℕ) : T (-((g:ℤ)+1)) * T (-((g:ℤ)+1)) * incl (p g) = PureCurve.reverse (p g) := by
  have h : -((g:ℤ)+1) + -((g:ℤ)+1) = -(order g:ℤ) := by unfold order;omega
  rw [p,map_add,map_add,map_pow,map_pow,incl_X,reverse_X,T_pow,T_pow,mul_one,
    mul_neg_one,←T_add,h,mul_add,←T_add,←T_add,
    show -(order g:ℤ) + (↑(2*g+1):ℤ) = -1 by unfold order;omega,
    show -(order g:ℤ) + 1 = -(↑(2*g+1):ℤ) by unfold order;omega,add_comm]

def model (g : ℕ) (hg : 0<g) : Data g := ⟨p g,branch g hg,reciprocal g⟩

variable (g : ℕ) (h : 0<g)
abbrev z := ζ (2*g)

def turn : Rotation (model g h) where
  z := (z g)^2
  a := z g
  relation := by
    have e : ((z g:ℂ)^2)^(2*g+1) = (z g:ℂ)^2 := by
      rw [pow_succ,←pow_mul,full_turn (by omega),one_mul]
    change C _ * C _ * p g = scale (↑((z g)^2):ℂ) (p g)
    rw [p,map_add,map_pow,variable_scale,Units.val_pow_eq_pow_val,mul_pow,←map_pow,e,map_pow];ring

theorem eigenvalue (n) : (turn g h).character n = (z g:ℂ)^(2*n+1) := by
  change (↑((z g)^2):ℂ)^(n+1) / (z g:ℂ) = _
  apply (div_eq_iff (Units.ne_zero _)).mpr
  rw [Units.val_pow_eq_pow_val,←pow_mul,←pow_succ];congr 1

theorem spectrum : (turn g h).Spectrum (4*g) := by
  have t : (z g:ℂ)^(4*g)=1 := by rw [show 4*g=2*(2*g) by omega,full_turn (by omega)]
  refine ⟨by omega,fun i u => ?_⟩
  rw [eigenvalue]
  refine ⟨?_,upper_turn (by omega) (by omega)⟩
  rw [←pow_mul,Nat.mul_comm,pow_mul,t,one_pow]

end Odd
end SharpPeriods.PureHyperHodge
