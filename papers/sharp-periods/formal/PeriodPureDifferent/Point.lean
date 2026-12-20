module

public import PeriodPureFiniteLine

@[expose] public section

/-! # Functionals supported at a point as rank-one specialized multiplication matrices -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureDifferent
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar


variable (G:Generator ℂ R)
variable (x:A→ₐ[ℂ]ℂ)
open PureFiniteLine (I)

abbrev base:=x.comp (IsScalarTower.toAlgHom ℂ R A)
abbrev coord (u:A) (i:J):=base (R:=R) x (b.equivFun u i)

structure Parameter (p:R→ₐ[ℂ]ℂ) where
  r : R
  zero : p r=0
  unit : G.D r=1
  divides : ∀s:R,p s=0 → r ∣ s

structure Test where
  f : D R A →+ ℂ
  onto : Surjective f
  product : ∀(u:A) v,f (u • v)=x u*f v
  zero : ∀t:Ω A,f (res b G.D t)=0

variable {b G x}
namespace Test
variable (Q:Test b G x)

def u : A:=b.equivFun.symm fun i=>algebraMap ℂ R (Q.f (b.dualBasis i))

theorem coefficients (i):b.equivFun Q.u i=algebraMap ℂ R (Q.f (b.dualBasis i)):=by
  rw [u,LinearEquiv.apply_symm_apply]

theorem value (i):coord b x Q.u i=Q.f (b.dualBasis i):=by
  rw [coord,coefficients,AlgHom.commutes,Algebra.algebraMap_self_apply]

theorem actR (a:R) (v:D R A):Q.f (a • v)=base x a*Q.f v:=by
  rw [←IsScalarTower.algebraMap_smul A,Q.product];rfl

theorem identify (v:D R A):base x (v Q.u)=Q.f v:=by
  conv_rhs=>rw [←b.dualBasis.sum_repr v,map_sum]
  rw [u,Module.Basis.equivFun_symm_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Q.actR,Module.Basis.dualBasis_repr,map_smul,smul_eq_mul,map_mul,AlgHom.commutes,
    Algebra.algebraMap_self_apply,mul_comm]

theorem eigen (t:A) (i:J):coord b x (t*Q.u) i=x t*coord b x Q.u i:=by
  have k:=Q.identify (t • b.dualBasis i)
  rw [act,Q.product,Module.Basis.dualBasis_apply,←Q.value] at k
  exact k

theorem rank (i j):base x (rho b Q.u i j)=x (b j)*coord b x Q.u i:=by
  rw [Algebra.leftMulMatrix_eq_repr_mul,mul_comm]
  exact Q.eigen _ _

theorem detects (t:A) (k:x t=1) (r:R) (v:base x r=0):¬algebraMap R A r∣t*Q.u:=by
  rintro ⟨y,e⟩
  obtain ⟨a,h⟩:=Q.onto 1
  have w:=Q.identify (t • a)
  rw [Q.product,k,h,one_mul,act,e,←Algebra.smul_def,map_smul,smul_eq_mul,map_mul,v,zero_mul] at w
  exact zero_ne_one w

end Test
end SharpPeriods.PureDifferent
