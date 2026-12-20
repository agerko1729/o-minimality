module

public import PeriodPureMonicProj.Coordinates

@[expose] public section

/-! # Degree bounds on the coefficients after reducing a power of the root -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureMonicProj
open Koszul Schemes PureCurve PureAdjunction PureMonic LaurentPolynomial
variable {m d : ℕ} (H : Data m d)

def expansion (n:ℕ) := H.fw.terms (y H.f ^ n)

theorem expand (n) :
    ψ H ^ n = ∑j,c H.t (incl (expansion H n j))*ψ H^j.val:=by
  have t:=H.middle.sum (H.middle.terms (ψ H ^ n))
  rw [LinearEquiv.symm_apply_apply] at t
  rw [t]
  refine Finset.sum_congr rfl fun j _=>?_
  have e:=H.termsW (y H.f ^ n) j
  rw [map_pow,u_y] at e
  rw [e];rfl

theorem twist (n:ℕ) (j:Fin (m+1)) :
    incl (expansion H n j)=
      T (((n:ℤ)-j.val)*d)*PureCurve.reverse (H.eg.terms (y H.g^n) j):=by
  have h:=H.termsE (y H.g^n) j
  have e:=H.termsW (y H.f^n) j
  rw [map_pow,u_y] at e
  rw [map_pow,v_y,mul_pow,τ_pow,Degree.scale,e] at h
  apply (isUnit_T ((n:ℤ)*(-(d:ℤ)))).mul_left_cancel
  rw [←mul_assoc,←T_add,show (n:ℤ)*(-(d:ℤ))+((n:ℤ)-j.val)*d=PureLaurent.weights m d j by unfold PureLaurent.weights;ring]
  exact h

theorem bound (n:ℕ) (j:Fin (m+1)) (a:j.val≤n) :
    (expansion H n j).natDegree ≤ (n-j.val)*d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [←left_at,twist,right,ite_eq_right]
  have t:((n:ℤ)-j.val)*d<k:=by exact_mod_cast hk
  omega

end SharpPeriods.PureMonicProj
