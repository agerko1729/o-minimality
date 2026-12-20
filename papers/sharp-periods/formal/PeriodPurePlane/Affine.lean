module

public import PeriodPurePlane.Equivalence

@[expose] public section

/-! # Affine coordinate parameters on the two distinguished opens -/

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

abbrev W := basic (0:Fin 3)
abbrev E := basic (1:Fin 3)
abbrev J := join (0:Fin 3) 1
theorem mw : 0∈W.val:=by simp [W,basic]
theorem me : 1∈E.val:=by simp [E,basic]
theorem wj : 0∈J.val:=left _ _ mw
theorem ej : 1∈J.val:=right _ _ me

def west : Param p F W mw (reciprocal d g).f where
  a:=1
  b:=Polynomial.X
  eq:=rfl
  pivot:=map_one _
  unit k h:=by
    rw [Finset.mem_singleton.mp h]
    exact isUnit_one.map (c (reciprocal d g).f)
  fromBase:=Polynomial.aeval (ratios p W mw 1)
  left:=by rw [map_one]; exact (Proj.frac_self ..).symm
  right:=Polynomial.aeval_X _
  ext u v _ h:=Polynomial.algHom_ext h

def east : Param p F E me (reciprocal d g).g where
  a:=Polynomial.X
  b:=1
  eq:=rfl
  pivot:=map_one _
  unit k h:=by
    rw [Finset.mem_singleton.mp h]
    exact isUnit_one.map (c (reciprocal d g).g)
  fromBase:=Polynomial.aeval (ratios p E me 0)
  left:=Polynomial.aeval_X _
  right:=by rw [map_one]; exact (Proj.frac_self ..).symm
  ext u v h _:=Polynomial.algHom_ext h

theorem unit : IsUnit (ratios p J wj 1) :=
  IsUnit.of_mul_eq_one (ratios p J ej 0) ((Proj.frac_mul ..).trans (Proj.frac_self ..))

def laurent (x:Aˣ) : L→ₐ[ℂ]A where
  __:=LaurentPolynomial.eval₂ (algebraMap ℂ A) x
  commutes' r:=by rw [←LaurentPolynomial.C_eq_algebraMap];exact LaurentPolynomial.eval₂_C ..

theorem laurent_one (x:Aˣ):laurent x (T 1)=x:=by
  change LaurentPolynomial.eval₂ (algebraMap ℂ A) x (T 1)=_
  rw [LaurentPolynomial.eval₂_T,zpow_one]

end SharpPeriods.PurePlane
