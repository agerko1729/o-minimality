module

public import PeriodPureEmbedded.Clear

@[expose] public section

/-! # Transcendence degree of a cone over a dense affine chart -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureEmbedded
open Polynomial
variable {I B:Type} [CommRing B] [Algebra ℂ B] (q:I→B) {i:I} (h:q i=1) (g:Surjective (PureNormalization.eval q))

variable [IsDomain B]

include h g in
theorem algebraic : Algebra.IsAlgebraic (cone q) (Polynomial B):=by
  refine ⟨fun x=>?_⟩
  obtain ⟨n,t⟩:= clear q h g x
  let u:cone q:=⟨X^n,(cone q).pow_mem (variableX q h) n⟩
  let v:cone q:=⟨x*X^n,t⟩
  refine ⟨C u*X-C v,?_,?_⟩
  · intro k
    have e:=congrArg (fun p:Polynomial (cone q)=>p.coeff 1) k
    simp at e
    exact pow_ne_zero n X_ne_zero (congrArg Subtype.val e)
  · rw [map_sub,map_mul,aeval_C,aeval_C,aeval_X]
    exact sub_eq_zero.mpr (mul_comm _ _)

include h g in
theorem dimension : Algebra.trdeg ℂ (PureCone.Ring q)=Algebra.trdeg ℂ B+1:=by
  have:=algebraic q h g
  have v:Algebra.trdeg ℂ (cone q)=Algebra.trdeg ℂ (Polynomial B):=by
    rw [←trdeg_add_eq ℂ (cone q) (A:=Polynomial B),trdeg_eq_zero (R:=cone q),add_zero]
  rw [show Algebra.trdeg ℂ (PureCone.Ring q)=_ from v,←trdeg_add_eq ℂ B]
  simp [Polynomial.trdeg_of_isDomain]

end SharpPeriods.PureEmbedded
