module

public import PeriodPureEmbedded.Model

@[expose] public section

/-! # Clearing denominators in the homogeneous cone algebra -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureEmbedded
open Polynomial
variable {I B:Type} [CommRing B] [Algebra ℂ B] (q:I→B) {i:I} (h:q i=1) (g:Surjective (PureNormalization.eval q))

abbrev cone:Subalgebra ℂ (Polynomial B):=(PureCone.build q).range

theorem sectionX (j):C (q j)*X ∈ cone q:=by
  rw [←pow_one X,C_mul_X_pow_eq_monomial]
  exact ⟨MvPolynomial.X j,PureCone.point_val q j⟩

include h in
theorem variableX : (X:Polynomial B)∈cone q:=by
  have k:=sectionX q i
  rwa [h,map_one,one_mul] at k

def Clears (p:Polynomial B):=∃n:ℕ,p*X^n∈cone q

theorem clears (p:Polynomial B) (t:p∈cone q):Clears q p:=⟨0,by rw [pow_zero,mul_one];exact t⟩

include h in
theorem plus {u v} (a:Clears q u) (b:Clears q v):Clears q (u+v):=by
  obtain ⟨k,a⟩:=a
  obtain ⟨l,b⟩:=b
  have w:=variableX q h
  refine ⟨k+l,?_⟩
  rw [show (u+v)*X^(k+l)=(u*X^k)*X^l+(v*X^l)*X^k by rw [pow_add];ring]
  exact (cone q).add_mem ((cone q).mul_mem a ((cone q).pow_mem w _)) ((cone q).mul_mem b ((cone q).pow_mem w _))

theorem times {u v} (a:Clears q u) (b:Clears q v):Clears q (u*v):=by
  obtain ⟨k,a⟩:=a
  obtain ⟨l,b⟩:=b
  exact ⟨k+l,by rw [pow_add,mul_mul_mul_comm];exact (cone q).mul_mem a b⟩

include h g in
theorem clear (p:Polynomial B) : Clears q p:=by
  have a (r:B):Clears q (C r):=by
    obtain ⟨u,rfl⟩:=g r
    change Clears q (C (MvPolynomial.aeval q u))
    induction u using MvPolynomial.induction_on with
    | C z=>rw [MvPolynomial.aeval_C];exact clears q _ ((cone q).algebraMap_mem z)
    | add u v a b=> rw [map_add,map_add];exact plus q h a b
    | mul_X u j a=>rw [map_mul,MvPolynomial.aeval_X,map_mul];exact times q a ⟨1,by rw [pow_one];exact sectionX ..⟩
  induction p using Polynomial.induction_on' with
  | add u v a b=>exact plus q h a b
  | monomial n r=>
    rw [←C_mul_X_pow_eq_monomial]
    exact times q (a r) (clears q _ ((cone q).pow_mem (variableX q h) _))

end SharpPeriods.PureEmbedded
