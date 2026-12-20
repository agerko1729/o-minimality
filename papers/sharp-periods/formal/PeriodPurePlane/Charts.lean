module

public import PeriodPurePlane.Overlap

@[expose] public section

/-! # Compatibility of affine maps on the Laurent intersection -/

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

open PureMonicProj (τ τ_add τ_zero τ_unit X ψ)
variable {p} (h:Presentation p F)

theorem west_eq (k:Fin 3):
    (reciprocal d g).u (root (reciprocal d g).f 1 Polynomial.X k)=root (reciprocal d g).t 1 (T 1) k:=by
  fin_cases k
  · change (reciprocal d g).u (c _ 1)=c _ 1
    rw [map_one,map_one,map_one]
  · exact PureMonicProj.u_x _
  exact PureMonicProj.u_y _

theorem east_eq (k:Fin 3):
    (reciprocal d g).v (root (reciprocal d g).g Polynomial.X 1 k)*τ (reciprocal d g) 1=
      root (reciprocal d g).t 1 (T 1) k:=by
  let H:=reciprocal d g
  have z:τ H (-1)*τ H 1=1:=by rw [←τ_add,neg_add_cancel,τ_zero]
  fin_cases k
  · change H.v (X H.g)*τ H 1=c H.t 1
    rw [PureMonicProj.v_x,z,map_one]
  · change H.v (c H.g 1)*τ H 1=τ H 1
    rw [map_one,map_one,one_mul]
  change H.v (y H.g)*τ H 1=ψ H
  rw [PureMonicProj.v_y,Nat.cast_one,mul_right_comm,z,one_mul]

def charts : Both p 0 1 (reciprocal d g).u (reciprocal d g).v where
  w:=(west p d g).chart h d
  e:=(east p d g).chart h d
  o:=(joint p d g).chart h d
  l:=by
    refine pivot_ext _ _ _ _ 0 mw fun k=>?_
    rw [AlgHom.comp_apply,Proj.res_frac,AlgHom.comp_apply]
    change (joint p d g).chart h d (ratios p J wj k)=
      (reciprocal d g).u ((west p d g).chart h d (ratios p W mw k))
    rw [Param.frac,Param.frac]
    exact (west_eq d g k).symm
  r:=by
    refine pivot_ext _ _ _ _ 1 me fun k=>?_
    rw [AlgHom.comp_apply,Proj.res_frac,AlgHom.comp_apply]
    let v:=(joint p d g).chart h d
    have e:v (ratios p J wj 1)=τ (reciprocal d g) 1:=(joint p d g).frac h d 1
    change v (ratios p J ej k)=(reciprocal d g).v ((east p d g).chart h d (ratios p E me k))
    apply (τ_unit (reciprocal d g) 1).mul_right_cancel
    conv_lhs=>rw [←e,←map_mul,show ratios p J ej k*ratios p J wj 1=ratios p J wj k from Proj.frac_mul ..]
    rw [Param.frac,Param.frac]
    exact (east_eq d g k).symm

end SharpPeriods.PurePlane
