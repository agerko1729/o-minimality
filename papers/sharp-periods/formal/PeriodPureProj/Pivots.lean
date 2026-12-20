module

public import PeriodPureProj.Normal
public import PeriodPureCurve.Coordinates

@[expose] public section

/-! # The two normalized affine charts of the projective line -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureProj
open Koszul SmoothProj
namespace Line
open PureCurve (P L)

abbrev R := MvPolynomial (Fin 2) ℂ
abbrev axes : Fin 2 → R := MvPolynomial.X
abbrev patch₁ (i : Fin 2) := patch axes (basic i)
abbrev west : Fin 2 := 0
abbrev east : Fin 2 := 1
theorem other (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide
theorem cases (i j : Fin 2) : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
abbrev coordinate (i : Fin 2) := Proj.frac ℂ axes (basic i) i.rev i (at_basic i)

def assign (i : Fin 2) : R →ₐ[ℂ] P :=
  MvPolynomial.aeval fun j => if j=i then 1 else Polynomial.X

theorem own (i) : assign i (axes i) = 1 := by rw [assign,axes,MvPolynomial.aeval_X,ite_eq_left rfl]
theorem opp (i) : assign i (axes i.rev) = Polynomial.X := by
  rw [assign,axes,MvPolynomial.aeval_X,ite_eq_right (other i)]

theorem pivot (i) : IsUnit (assign i (prodAt axes (basic i).val)) := by
  rw [prod_basic,own];exact isUnit_one

def aff (i) : patch₁ i →ₐ[ℂ] P := evaluate axes (basic i) (assign i) (pivot i)
theorem variable_eq (i) : aff i (coordinate i) = Polynomial.X :=
  (normalized _ _ _ _ _ _ _ (own i)).trans (opp i)

theorem chart_ext {B : Type} [CommRing B] [Algebra ℂ B] {i} {f g : patch₁ i →ₐ[ℂ] B}
    (h : f (coordinate i) = g (coordinate i)) : f = g := by
  apply pivot_ext _ _ _ _ i (at_basic i)
  intro j
  rcases cases i j with rfl|rfl
  · rw [Proj.frac_self,map_one,map_one]
  exact h

def affine (i : Fin 2) : patch₁ i ≃ₐ[ℂ] P :=
  AlgEquiv.ofAlgHom (aff i) (Polynomial.aeval (coordinate i))
    (Polynomial.algHom_ext (by rw [AlgHom.comp_apply,Polynomial.aeval_X,variable_eq];rfl))
    (chart_ext (by rw [AlgHom.comp_apply,variable_eq,Polynomial.aeval_X];rfl))

end Line
end SharpPeriods.PureProj
