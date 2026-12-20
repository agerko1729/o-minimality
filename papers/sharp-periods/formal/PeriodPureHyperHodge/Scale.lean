module

public import PeriodPureHyperelliptic.Polynomial
public import PeriodPureProj.Laurent

@[expose] public section

/-! # Scaling affine and Laurent coordinates over a complex curve -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperHodge
open PureCurve PureDouble PureHyperelliptic

def scale (z : ℂ) : P →ₐ[ℂ] P := Polynomial.aeval (Polynomial.C z * Polynomial.X)

theorem variable_scale (z : ℂ) : scale z Polynomial.X = Polynomial.C z * Polynomial.X :=
  Polynomial.aeval_X _

theorem chain (z : ℂ) (p : P) : PureCurve.dx (scale z p) = Polynomial.C z * scale z (PureCurve.dx p) := by
  have e : PureCurve.dx (scale z Polynomial.X) = scale z (PureCurve.dx Polynomial.X) • Polynomial.C z := by
    rw [variable_scale,Derivation.leibniz,dx_X,←Polynomial.algebraMap_eq,Derivation.map_algebraMap,
      smul_zero,add_zero,smul_eq_mul,mul_one,map_one,one_smul]
  rw [chain_polynomial PureCurve.dx _ PureCurve.dx (scale z) e,smul_eq_mul,mul_comm]

theorem coefficient (z : ℂ) (p : P) (i : ℕ) : (scale z p).coeff i = z^i*p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,Polynomial.coeff_add,Polynomial.coeff_add,a,b,mul_add]
  | monomial n a =>
    nth_rw 1 [←Polynomial.C_mul_X_pow_eq_monomial]
    rw [map_mul,map_pow,variable_scale,mul_pow,←Polynomial.algebraMap_eq,AlgHom.commutes,
      Polynomial.algebraMap_eq,←map_pow,←mul_assoc,←map_mul,Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial,Polynomial.coeff_monomial]
    split_ifs with h
    · rw [h,mul_comm]
    exact (mul_zero _).symm

open LaurentPolynomial
def stretch (z : ℂˣ) : L →ₐ[ℂ] L := PureProj.laurent ((Units.map (algebraMap ℂ L) z) * (isUnit_T 1).unit)

theorem variable_stretch (z : ℂˣ) : stretch z (T 1) = C (z:ℂ) * T 1 := by
  rw [stretch,PureProj.laurent_var,Units.val_mul,IsUnit.unit_spec,C_eq_algebraMap];rfl

theorem inverse_stretch (z : ℂˣ) : stretch z (T (-1)) = C (↑z⁻¹:ℂ) * T (-1) := by
  apply ((isUnit_T 1).map (stretch z)).mul_left_cancel
  rw [←map_mul,variable_stretch,mul_mul_mul_comm,←map_mul,←Units.val_mul,mul_inv_cancel,Units.val_one,
    ←T_add,add_neg_cancel,T_zero,map_one,map_one,one_mul]

theorem west (z : ℂˣ) : incl.comp (scale z) = (stretch z).comp incl := by
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply,AlgHom.comp_apply,variable_scale,map_mul,←Polynomial.algebraMap_eq,AlgHom.commutes,
    incl_X,variable_stretch,C_eq_algebraMap]

theorem east (z : ℂˣ) : reverse.comp (scale (↑z⁻¹:ℂ)) = (stretch z).comp reverse := by
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply,AlgHom.comp_apply,variable_scale,map_mul,←Polynomial.algebraMap_eq,AlgHom.commutes,
    reverse_X,inverse_stretch,C_eq_algebraMap]

theorem reciprocal_stretch (z : ℂˣ) (g : ℕ) :
    stretch z (T (-((g:ℤ)+1))) = C ((↑z⁻¹:ℂ)^(g+1)) * T (-((g:ℤ)+1)) := by
  have t : (T (-1) : L)^(g+1) = T (-((g:ℤ)+1)) := by rw [T_pow,mul_neg_one,Nat.cast_add,Nat.cast_one]
  rw [←t,map_pow,inverse_stretch,mul_pow,map_pow]

end SharpPeriods.PureHyperHodge
