module

public import PeriodPureCurve.Coordinates

@[expose] public section

/-! # Laurent powers in the two affine charts of the projective line -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCurve
open DeRham

open Polynomial LaurentPolynomial

abbrev term (n : ℤ) (a : ℂ) : L := AddMonoidAlgebra.single n a

theorem mon (s : ℤ) (n : ℕ) (a : ℂ) :
    Polynomial.aeval (T s : L) (Polynomial.monomial n a) = term (n*s) a := by
  rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,T_pow,
    ←LaurentPolynomial.C_eq_algebraMap,←single_eq_C_mul_T]

theorem lower (n : ℕ) (a : ℂ) : incl (monomial n a) = term n a := by
  rw [incl,mon,mul_one]

theorem upper (s : ℤ) (n : ℕ) (a : ℂ) : T s * reverse (monomial n a) = term (s-n) a := by
  rw [reverse,mon,mul_neg_one]
  change AddMonoidAlgebra.single s 1 * AddMonoidAlgebra.single _ _ = AddMonoidAlgebra.single _ _
  rw [AddMonoidAlgebra.single_mul_single,one_mul,sub_eq_add_neg]

theorem left (x : P) (i : ℤ) :
    (incl x).coeff i = if 0 ≤ i then x.coeff i.toNat else 0 := by
  induction x using Polynomial.induction_on' with
  | add x y hx hy =>
    rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hx,hy,Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [lower,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,coeff_monomial]
    split_ifs <;> first | rfl | omega

theorem right (s : ℤ) (x : P) (i : ℤ) :
    (T s * reverse x).coeff i = if i ≤ s then x.coeff (s-i).toNat else 0 := by
  induction x using Polynomial.induction_on' with
  | add x y hx hy =>
    rw [map_add,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hx,hy,Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [upper,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,coeff_monomial]
    split_ifs <;> first | rfl | omega

theorem left_at (x : P) (n : ℕ) : (incl x).coeff n = x.coeff n := by
  rw [left,ite_eq_left (by omega),Int.toNat_natCast]

theorem right_at (s : ℤ) (x : P) (n : ℕ) : (T s * reverse x).coeff (s-n) = x.coeff n := by
  rw [right,ite_eq_left (by omega),sub_sub_self,Int.toNat_natCast]

theorem incl_injective : Injective incl := by
  intro x y h
  ext n
  rw [←left_at x n,←left_at y n,h]

theorem twist_injective (s : ℤ) : Injective (fun x => T s * reverse x) := by
  intro x y h
  ext n
  rw [←right_at s x n,←right_at s y n,show T s * reverse x = T s * reverse y from h]

theorem negative {s : ℤ} (hs : s < 0) {x y : P} (h : incl x = T s * reverse y) :
    x = 0 ∧ y = 0 := by
  have e : x = 0 := by
    ext n
    rw [←left_at x n,h,right,ite_eq_right (by omega),Polynomial.coeff_zero]
  exact ⟨e,twist_injective s (by simp only [←h,e,map_zero,mul_zero])⟩

end SharpPeriods.PureCurve
