module

public import PeriodPureCurve.Coordinates
public import PeriodPureProj.Normal

@[expose] public section

/-! # Evaluation of Laurent polynomials at an invertible coordinate -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureProj
open Koszul SmoothProj

open PureCurve (L)
open LaurentPolynomial
variable {B : Type} [CommRing B] [Algebra ℂ B] (x : Bˣ)

def laurent : L →ₐ[ℂ] B :=
  { eval₂ (algebraMap ℂ B) x with
    commutes' c := by
      change eval₂ (algebraMap ℂ B) x (algebraMap ℂ L c) = _
      rw [←C_eq_algebraMap,eval₂_C] }

theorem laurent_var : laurent x (T 1) = x := by
  change eval₂ _ _ (T 1) = _
  rw [eval₂_T,zpow_one]

theorem laurent_ext {f g : L →ₐ[ℂ] B} (h : f (T 1) = g (T 1)) : f = g := by
  have e : f (T (-1)) = g (T (-1)) := by
    apply ((isUnit_T 1).map f).mul_left_cancel
    rw [←map_mul,h,←map_mul,←T_add,add_neg_cancel,T_zero,map_one,map_one]
  apply AlgHom.ext
  intro v
  induction v using LaurentPolynomial.induction_on with
  | h_C c => rw [C_eq_algebraMap,f.commutes,g.commutes]
  | h_add a b => rw [map_add,map_add,a,b]
  | h_C_mul_T n c z => rw [T_add,←mul_assoc,map_mul f,map_mul g,z,h]
  | h_C_mul_T_Z n c z => rw [sub_eq_add_neg,T_add,←mul_assoc,map_mul f,map_mul g,z,e]

end SharpPeriods.PureProj
