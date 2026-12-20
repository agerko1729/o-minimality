module

public import PeriodPureDifferent.Point

@[expose] public section

/-! # Local division and nondegeneracy of the trace on Kähler differentials -/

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

variable {b G x}
namespace Test
variable (Q:Test b G x) (P:Parameter G (base (R:=R) x)) {t z:A}

theorem divided (h:x t=0) : ∃z:A,t*Q.u=P.r • z:=by
  have k (i):P.r∣b.equivFun (t*Q.u) i:=P.divides _ (by change coord b x (t*Q.u) i=0;rw [Q.eigen,h,zero_mul])
  choose w e using k
  refine ⟨b.equivFun.symm w,b.equivFun.injective ?_⟩
  rw [map_smul,LinearEquiv.apply_symm_apply]
  exact funext e

theorem divide (e:t*Q.u=P.r • z) (i:J):
    coord b x z i=∑j,base x (G.D (rho b t i j))*coord b x Q.u j:=by
  have h:=congrFun (congrArg b.equivFun e) i
  rw [action_coord,map_smul] at h
  change (∑j,rho b t i j*b.equivFun Q.u j)=P.r*b.equivFun z i at h
  have k:=congrArg (fun u:R=>base x (G.D u)) h.symm
  rw [Derivation.leibniz,P.unit,smul_eq_mul,smul_eq_mul,mul_one,map_add,map_mul,P.zero,zero_mul,zero_add,
      map_sum,map_sum] at k
  refine k.trans (Finset.sum_congr rfl fun j _=>?_)
  have v:G.D (b.equivFun Q.u j)=0:=by rw [Q.coefficients,Derivation.map_algebraMap]
  rw [Derivation.leibniz,v,smul_zero,zero_add,smul_eq_mul,map_mul,mul_comm]

omit [DecidableEq J] in
theorem evaluation (z:A):x z=∑i,x (b i)*coord b x z i:=by
  nth_rw 1 [←b.sum_repr z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun _ _=>?_
  rw [Algebra.smul_def,map_mul,mul_comm];rfl

theorem kills (e:t*Q.u=P.r • z) : x z=0:=by
  have k:=Q.zero (δ A t)
  rw [←Q.identify,formula,Matrix.trace_mul_comm] at k
  rw [evaluation (b:=b)]
  refine Eq.trans ?_ k
  change _=base x (∑i,∑j,G.D (rho b t i j)*rho b Q.u j i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Q.divide P e,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [map_mul,Q.rank,mul_left_comm]

include Q P in
theorem impossible [IsDomain R] [IsDomain A] [IsNoetherianRing A] [Module.Projective A (Ω A)] : False := by
  have a:I x≠⊥:=by
    intro h
    have k:algebraMap R A P.r∈I x:=P.zero
    rw [h] at k
    have u:P.r=0:=PureFiniteLine.faithful b (k.trans (map_zero _).symm)
    exact one_ne_zero (P.unit.symm.trans (by rw [u,map_zero]))
  obtain ⟨s,w,c,v,l,k⟩:=PureFiniteLine.principal b G x a
  obtain ⟨z,e⟩:=Q.divided P v
  obtain ⟨y,q⟩:=k z (Q.kills P e)
  apply Q.detects s c P.r P.zero
  refine ⟨y,mul_left_cancel₀ l ?_⟩
  rw [mul_left_comm w s,e,Algebra.smul_def,mul_left_comm s,q,mul_left_comm]

end Test
end SharpPeriods.PureDifferent
