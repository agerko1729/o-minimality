module

public import PeriodPureMonicProj

@[expose] public section

/-! # Scaling and dehomogenization of a ternary form -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

abbrev Poly:=MvPolynomial (Fin 3) ℂ
abbrev V (R:Type):=Fin 3→R
abbrev Exp:=Fin 3→₀ℕ

variable {F:Poly} (h:F.IsHomogeneous n)
include h in
theorem total {a:Exp} (ha:a∈F.support) : a 0+a 1+a 2=n:=by
  have e:F∈homogeneousSubmodule (Fin 3) ℂ n:=h
  rw [homogeneousSubmodule_eq_finsupp_supported] at e
  have v:Finsupp.degree a=n:=e ha
  rwa [Finsupp.degree_eq_sum,Fin.sum_univ_three] at v

theorem evaluate (G:Poly) (u:V A) :
    aeval u G=∑a∈G.support,algebraMap ℂ A (G.coeff a)*(u 0^a 0*u 1^a 1*u 2^a 2) := by
  conv_lhs=>rw [G.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [aeval_monomial,Finsupp.prod_pow,Fin.prod_univ_three]

include h in
theorem scaling (u:V A) (r:A):aeval (fun i=>r*u i) F=r^n*aeval u F:=by
  rw [evaluate,evaluate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj=>?_
  rw [←total h hj,pow_add,pow_add,mul_pow,mul_pow,mul_pow]
  ring

theorem post (u:V A) (f:A→ₐ[ℂ]B) (G:Poly) : f (aeval u G)=aeval (fun i=>f (u i)) G :=
  DFunLike.congr_fun (comp_aeval u f) G

def axis : V ℂ := ![0,0,1]
def cut (a b:A) (G:Poly) : Polynomial A := aeval ![Polynomial.C a,Polynomial.C b,Polynomial.X] G

theorem cut_sum (a b:A) (G:Poly) : cut a b G=∑j∈G.support,
    Polynomial.monomial (j 2) (algebraMap ℂ A (G.coeff j)*(a^j 0*b^j 1)):=by
  rw [cut,evaluate]
  refine Finset.sum_congr rfl fun j _=>?_
  change Polynomial.C (algebraMap ℂ A (G.coeff j))*(Polynomial.C a^j 0*Polynomial.C b^j 1*Polynomial.X^j 2)=_
  rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,←mul_assoc]

end SharpPeriods.PurePlane
