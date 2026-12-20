module

public import PeriodPureProj.Laurent
public import PeriodPureProj.Pivots
public import PeriodPureProj.Atlas

@[expose] public section

/-! # Identification of the overlap and both restriction maps on the projective line -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureProj
open Koszul SmoothProj
namespace Line
open PureCurve (P L)

open LaurentPolynomial
abbrev both := join west east
abbrev torus := patch axes both
theorem here : west ∈ both.val := left west east (at_basic west)
theorem there : east ∈ both.val := right west east (at_basic east)
abbrev t := Proj.frac ℂ axes both east west here
abbrev z := Proj.frac ℂ axes both west east there
theorem tz : t*z=1 := (Proj.frac_mul ..).trans (Proj.frac_self ..)
def x : torusˣ := ⟨t,z,tz,(mul_comm _ _).trans tz⟩

def ordinary := PureCurve.incl.comp (assign west)
theorem at_w : ordinary (axes west) = 1 := by rw [ordinary,AlgHom.comp_apply,own,map_one]
theorem at_e : ordinary (axes east) = T 1 := by
  rw [ordinary,AlgHom.comp_apply,show east = west.rev from rfl,opp,PureCurve.incl_X]

theorem unit : IsUnit (ordinary (prodAt axes both.val)) := by
  change IsUnit (ordinary (∏ i ∈ ({west} ∪ {east} : Finset (Fin 2)),axes i))
  rw [Finset.singleton_union,Finset.prod_pair (by decide : west ≠ east),map_mul,at_w,at_e,one_mul]
  exact isUnit_T 1

def val : torus →ₐ[ℂ] L := evaluate axes both ordinary unit

theorem val_t : val t = T 1 := (normalized _ _ _ _ _ _ _ at_w).trans at_e
theorem val_z : val z = T (-1) := by
  apply (isUnit_T (R:=ℂ) 1).mul_left_cancel
  rw [←T_add,add_neg_cancel,T_zero,←val_t,←map_mul,tz,map_one]

theorem overlap_ext {B : Type} [CommRing B] [Algebra ℂ B] {f g : torus →ₐ[ℂ] B}
    (h : f t = g t) : f = g := by
  apply pivot_ext _ _ _ _ west here
  intro j
  rcases cases west j with rfl|rfl
  · rw [Proj.frac_self,map_one,map_one]
  exact h

def overlap : torus ≃ₐ[ℂ] L := AlgEquiv.ofAlgHom val (laurent x)
  (laurent_ext (by rw [AlgHom.comp_apply,laurent_var];exact val_t))
  (overlap_ext (by rw [AlgHom.comp_apply,val_t,laurent_var];rfl))

def charts : Charts axes west east PureCurve.incl PureCurve.reverse where
  w := affine west
  e := affine east
  o := overlap
  l := chart_ext (by
    change val (Proj.res ℂ axes _ (coordinate west)) = PureCurve.incl (aff west (coordinate west))
    rw [variable_eq,PureCurve.incl_X,coordinate,Proj.res_frac]
    exact val_t)
  r := chart_ext (by
    change val (Proj.res ℂ axes _ (coordinate east)) = PureCurve.reverse (aff east (coordinate east))
    rw [variable_eq,PureCurve.reverse_X,coordinate,Proj.res_frac]
    exact val_z)

end Line
end SharpPeriods.PureProj
