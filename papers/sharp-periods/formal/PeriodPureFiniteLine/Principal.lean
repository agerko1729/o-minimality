module

public import PeriodPureFiniteLine.Cotangent

@[expose] public section

/-! # A local generator of the closed-point ideal by Nakayama’s lemma -/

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

variable [IsDomain R] [IsDomain A] [IsNoetherianRing A] [Module.Projective A (Ω A)]

omit [Module.Projective A (Ω A)] in
theorem proper (t:I x≠⊥):∃z∈I x,z∉N x:=by
  by_contra! h
  have k:I x≤I x • I x:=by rw [Ideal.smul_eq_mul];exact h
  obtain ⟨s,e,v⟩:=Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _
    (IsNoetherian.noetherian (I x)) k
  have c:s≠0:=by
    change x (s-1)=0 at e
    intro a;rw [a,map_sub,map_zero,map_one,zero_sub] at e
    exact one_ne_zero (neg_eq_zero.mp e)
  exact t (bot_unique fun y hy=>(mul_eq_zero.mp (v y hy)).resolve_left c)

include b G in
omit [DecidableEq J] [IsNoetherianRing A] in
theorem generator {z:A} (k:z∈I x) (u:z∉N x): I x≤Ideal.span {z} ⊔ N x:=by
  have h:jet x (δ A z)≠0:=by rw [jet_mem x k];exact mt Ideal.Quotient.eq_zero_iff_mem.mp u
  obtain ⟨l,v⟩:=detects x _ h
  let a:=l (δ A z)
  let Z:=Ideal.span {z} ⊔ N x
  have w:z∈Z:=(le_sup_left:Ideal.span {z}≤Z) (Ideal.subset_span (mem_singleton _))
  have c:IsUnit (p x a):=(isUnit_iff_ne_zero.mpr (show x a≠0 from v)).map (algebraMap ℂ A)
  intro y hy
  have e:=congrArg (jet x) (line b G l (δ A z) (δ A y))
  rw [map_smul,map_smul,jet_mem x hy,jet_mem x k] at e
  have d:a*y-l (δ A y)*z∈N x:=by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x (a*y-l (δ A y)*z)=0
    rw [map_sub,map_mul,map_mul,sub_eq_zero]
    exact e
  have f:a*y∈Z:=by
    simpa only [sub_add_cancel] using Z.add_mem ((le_sup_right:N x≤Z) d) (Z.mul_mem_left (l (δ A y)) w)
  have g:p x a*y∈Z:=by
    have h:=Z.sub_mem f ((le_sup_right:N x≤Z) (Ideal.mul_mem_mul (centered x a) hy))
    rwa [sub_mul,sub_sub_cancel] at h
  obtain ⟨s,t⟩:=c.exists_left_inv
  simpa only [←mul_assoc,t,one_mul] using Z.mul_mem_left s g

omit [DecidableEq J] in
include b G in
theorem principal (t:I x≠⊥):∃s z:A,x s=1 ∧ z∈I x ∧ z≠0 ∧ ∀y∈I x,z ∣ s*y:=by
  obtain ⟨z,k,u⟩:=proper x t
  have h:I x≤Ideal.span {z} ⊔ I x • I x:=by rw [Ideal.smul_eq_mul];exact generator b G x k u
  obtain ⟨s,l,q⟩:=Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (IsNoetherian.noetherian (I x)) le_rfl h
  change x (s-1)=0 at l
  rw [map_sub,map_one,sub_eq_zero] at l
  exact ⟨s,z,l,k,fun v=>u (v.symm ▸ (N x).zero_mem),
    fun y hy=>Ideal.mem_span_singleton.mp (q (Submodule.smul_mem_pointwise_smul y s _ hy))⟩

end SharpPeriods.PureFiniteLine
