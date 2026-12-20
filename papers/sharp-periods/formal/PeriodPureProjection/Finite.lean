module

public import PeriodPureProjection.Pivots

@[expose] public section

/-! # Finite algebras of normalized coordinate ratios on either side -/

noncomputable section
open Set
open Function (Injective Surjective)
open scoped Classical
namespace SharpPeriods.PureProjection
open PureNormalization (Poly eval System)
open PureCurve (P L)
variable {I R:Type} [CommRing R] [Algebra ℂ R] (p:I→R) (i j:I)

open PureProj (patch join left right)
open SmoothProj (basic prod_basic)
open Koszul (Face prodAt)


theorem generate : Surjective (eval (x p i)):=by
  intro y
  let B:=(eval (x p i)).range
  change y∈B
  refine Proj.induction ℂ p _ (P:=fun z=>z∈B) (fun k j t=>?_) B.algebraMap_mem
    (fun _ _ a b=>B.add_mem a b) (fun _ _ a b=>B.mul_mem a b) y
  have e:j=i:=Finset.mem_singleton.mp t
  subst j
  exact ⟨MvPolynomial.X k,MvPolynomial.aeval_X _ _⟩

theorem bind {A K:Type} [CommRing A] [CommRing K] [Algebra ℂ A] [Algebra ℂ K] (f:K→ₐ[ℂ]A):
    letI:=f.toRingHom.toAlgebra;IsScalarTower ℂ K A:=by
  let _:=f.toRingHom.toAlgebra
  exact .of_algebraMap_eq fun c=>(f.commutes c).symm

namespace Direction
variable {p i j} (h:Direction p i j)
include h

theorem integralSide : letI:=alg p i j;Algebra.IsIntegral P (W p i):=by
  let _:=alg p i j
  have :=bind (a p i j)
  let U:=Proj.Loc p (basic i)
  let v: W p i→ₐ[ℂ] U:=(Proj.chart ℂ p (basic i)).val
  let V:=v.comp (a p i j)
  let _:=V.toRingHom.toAlgebra
  have:=bind V
  let t: W p i→ₐ[P]U:={v.toRingHom with commutes':=fun _=>rfl}
  let q:=IsScalarTower.toAlgHom ℂ R U
  obtain ⟨u,m⟩:=(Proj.unit p _ (mem i)).exists_left_inv
  have e(k):u*q (p k)=t (x p i k):=by
    apply (Proj.unit p _ (mem i)).mul_right_cancel
    rw [mul_right_comm,m,one_mul]
    exact (Proj.clear p (basic i) k i (mem i)).symm
  have z:u*q (p i)=1:=m
  have w:u*q (p j)=algebraMap P U Polynomial.X:=by
    change u*q (p j)=v (a p i j Polynomial.X)
    rw [a,Polynomial.aeval_X,e];rfl
  have l:=h.integral P U q u (by rw [z];exact isIntegral_one) (by rw [w];exact isIntegral_algebraMap)
  have r (k):IsIntegral P (x p i k):=by
    apply (isIntegral_algHom_iff t Subtype.val_injective).mp
    rw [←e];exact l _
  refine ⟨fun y=>?_⟩
  obtain ⟨F,rfl⟩:=generate p i y
  change IsIntegral P (MvPolynomial.aeval (x p i) F)
  induction F using MvPolynomial.induction_on with
  | C a=>rw [MvPolynomial.aeval_C,IsScalarTower.algebraMap_apply ℂ P (W p i)];exact isIntegral_algebraMap
  | add a b h k=>rw [map_add];exact h.add k
  | mul_X a k w=>rw [map_mul,MvPolynomial.aeval_X];exact w.mul (r k)

theorem finite [Finite I] : letI:=alg p i j;Module.Finite P (W p i):=by
  let _:=alg p i j
  have:=bind (a p i j)
  have:=Algebra.FiniteType.of_surjective _ (generate p i)
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ P (W p i)
  have:=h.integralSide
  exact Algebra.IsIntegral.finite

end Direction
end SharpPeriods.PureProjection
