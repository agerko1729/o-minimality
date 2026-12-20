module

public import PeriodPurePlane.Affine

@[expose] public section

/-! # Laurent coordinates on the intersection -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

open Koszul PureProj
variable {R:Type} [CommRing R] [Algebra ℂ R] {p:V R} {F:Poly}
open PureAdjunction (c y q)
open PureCurve (P L incl)
open SmoothProj (basic)
open LaurentPolynomial (T isUnit_T)
variable (p) {m:ℕ} (d:F.IsHomogeneous (m+1)) (g:aeval axis F=1)

theorem extL (u v:L→ₐ[ℂ]A) (h:u (T 1)=v (T 1)):u=v:=by
  have e:u (T (-1))=v (T (-1)):=by
    apply ((isUnit_T 1).map u).mul_right_cancel
    conv_rhs=>rw [h]
    rw [←map_mul,←map_mul,←LaurentPolynomial.T_add,neg_add_cancel,LaurentPolynomial.T_zero,map_one,map_one]
  apply AlgHom.ext
  intro z
  induction z using LaurentPolynomial.induction_on with
  | h_C c => rw [LaurentPolynomial.C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes]
  | @h_add x y a b => rw [map_add,map_add,a,b]
  | h_C_mul_T n c t => rw [LaurentPolynomial.T_add,←mul_assoc,map_mul u,map_mul v,t,h]
  | h_C_mul_T_Z n c t => rw [sub_eq_add_neg,LaurentPolynomial.T_add,←mul_assoc,map_mul u,map_mul v,t,e]

def joint : Param p F J wj (reciprocal d g).t where
  a:=1
  b:=T 1
  eq:=by
    change Polynomial.mapAlgHom incl (cut 1 (Polynomial.X:P) F)=_
    rw [pushed,PureCurve.incl_X,map_one]
  pivot:=map_one _
  unit k h:=by
    change k∈({0} ∪ {1}:Finset (Fin 3)) at h
    rcases Finset.mem_union.mp h with h|h
    · rw [Finset.mem_singleton.mp h]
      exact isUnit_one.map (c (reciprocal d g).t)
    rw [Finset.mem_singleton.mp h]
    exact (isUnit_T 1).map (c (reciprocal d g).t)
  fromBase:=laurent (unit p).unit
  left:=by rw [map_one];exact (Proj.frac_self ..).symm
  right:=by rw [laurent_one,IsUnit.unit_spec]
  ext u v _ h:=extL u v h

end SharpPeriods.PurePlane
