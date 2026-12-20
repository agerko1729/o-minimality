module

public import PeriodPureFiniteLine.Injective

@[expose] public section

/-! # Detecting the cotangent direction at a closed point -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureFiniteLine
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar


variable (G:Generator ℂ R)
variable (x:A→ₐ[ℂ]ℂ)

abbrev I:=RingHom.ker x.toRingHom
abbrev N:=I x*I x
abbrev Q:=A ⧸ N x
abbrev π : A→ₐ[ℂ]Q x:=Ideal.Quotient.mkₐ ℂ _
abbrev p:A→ₐ[ℂ]A:=(Algebra.ofId ℂ A).comp x

theorem centered (u):u-p x u∈I x:=by
  change x (u-algebraMap ℂ A (x u))=0
  rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]

theorem vanishes {u v} (a:u∈I x) (b:v∈I x):π x u*π x v=0:=by
  rw [←map_mul];exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul a b)

def cotangent : Derivation ℂ A (Q x) where
  toLinearMap:=(π x).toLinearMap.comp (LinearMap.id-(p x).toLinearMap)
  map_one_eq_zero':=by change π x (1-p x 1)=0;rw [map_one,sub_self,map_zero]
  leibniz' u v:=by
    change π x (u*v-p x (u*v))=π x u*π x (v-p x v)+π x v*π x (u-p x u)
    have h:=vanishes x (centered x u) (centered x v)
    simp only [map_sub,map_mul] at h ⊢
    linear_combination -h

abbrev jet := (cotangent x).liftKaehlerDifferential

theorem jet_eq (a:A):jet x (δ A a)=π x (a-p x a):=by
  rw [jet,Derivation.liftKaehlerDifferential_comp_D];rfl

theorem jet_mem {a:A} (h:a∈I x) : jet x (δ A a)=π x a:=by
  rw [jet_eq,p,AlgHom.comp_apply,show x a=0 from h,map_zero,sub_zero]

theorem square {a:A} (h:a∈I x) (v:Ω A):a • jet x v=0:=by
  refine DeRham.one_induction (P:=fun v=>a • jet x v=0)
    (fun y=>?_) (by rw [map_zero,smul_zero]) (fun y z k l=>?_) (fun c y k=>?_) v
  · rw [jet_eq]
    exact vanishes x h (centered x y)
  · rw [map_add,smul_add,k,l,add_zero]
  rw [map_smul,smul_comm,k,smul_zero]

theorem detects [Module.Projective A (Ω A)] (v:Ω A) (t:jet x v≠0):∃l:Ω A→ₗ[A]A,l v∉I x:=by
  by_contra! h
  obtain ⟨s,c⟩:=Module.projective_def.mp (inferInstance:Module.Projective A (Ω A))
  apply t
  rw [←c v,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  refine Finset.sum_eq_zero fun i _=>?_
  rw [map_smul]
  exact square x (h ((Finsupp.lapply i).comp s)) i

end SharpPeriods.PureFiniteLine
