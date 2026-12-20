module

public import PeriodPureFiniteLine.Higher

@[expose] public section

/-! # Nondegeneracy of the trace differential over the generic point -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureFiniteLine
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable [IsDomain R] [IsDomain A]

variable (G:Generator ℂ R)

open Matrix
omit [Algebra ℂ R] [Algebra ℂ A] [IsScalarTower ℂ R A] in
include b in
theorem divides {x:A} (h:x≠0):∃r:R,r≠0 ∧ x∣algebraMap R A r:=by
  let F:=rho b x
  have k:F.det≠0:=by
    intro t
    obtain ⟨v,a,c⟩:=exists_mulVec_eq_zero_iff.mpr t
    obtain ⟨z,rfl⟩:=b.equivFun.surjective v
    rw [←action_coord] at c
    have e:x*z=0:=b.equivFun.injective (c.trans (map_zero _).symm)
    exact a (by rw [(mul_eq_zero.mp e).resolve_left h,map_zero])
  refine ⟨_,k,b.equivFun.symm (F.adjugate *ᵥ b.equivFun 1),b.equivFun.injective ?_⟩
  rw [action_coord,LinearEquiv.apply_symm_apply,mulVec_mulVec,Matrix.mul_adjugate,smul_mulVec,one_mulVec,
    Algebra.algebraMap_eq_smul_one,map_smul]

omit [Algebra ℂ R] [Algebra ℂ A] [IsScalarTower ℂ R A] in
include b in
theorem dual {x:A} {v:D R A} (h:x • v=0) (k:v≠0):x=0:=by
  by_contra a
  obtain ⟨r,s,y,t⟩:=divides b a
  have e:r • v=0:=by rw [←IsScalarTower.algebraMap_smul A,t,mul_comm,mul_smul,h,smul_zero]
  apply k
  apply LinearMap.ext
  intro z
  have w:r*v z=0:=DFunLike.congr_fun e z
  exact (mul_eq_zero.mp w).resolve_left s

theorem nonzero (x:R) (k:G.D x=1):res b G.D (root (A:=A) G)≠0:=by
  have := b.index_nonempty
  have : CharZero R:=charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have e:δ A (algebraMap R A x)=root G:=by rw [image G,k,map_one,one_smul]
  have u:deriv G.D (rho b (algebraMap R A x))=1:=by
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    ext i j:1
    change G.D (x*(1:M J R) i j)=_
    by_cases h:i=j
    · rw [h,Matrix.one_apply_eq,mul_one,k]
    rw [Matrix.one_apply_ne h,mul_zero,map_zero]
  intro h
  have t:=DFunLike.congr_fun h 1
  rw [←e,formula,map_one,one_mul,u,trace_one] at t
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero t

theorem injective [Module.Projective A (Ω A)] (x:R) (k:G.D x=1) : Injective (res b G.D):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  obtain ⟨a,c,t,e⟩:=span b G v
  have l:=congrArg (res b G.D) e
  rw [map_smul,map_smul,h,smul_zero] at l
  rw [dual b l.symm (nonzero b G x k),zero_smul] at e
  exact (smul_eq_zero.mp e).resolve_left t

end SharpPeriods.PureFiniteLine
