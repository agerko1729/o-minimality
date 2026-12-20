module

public import PeriodVeryGeneral

@[expose] public section

/-! # Clearing the obstruction to lifting a relation in a finite span -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLift
variable {A M N:Type} [CommRing A] [IsDomain A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (f:M→ₗ[A]N)

abbrev multiples (I:Ideal A) (M:Type) [AddCommGroup M] [Module A M] := I • (⊤:Submodule A M)

def Solves (T:Submodule A N) (a:A) : Prop :=
  ∀(I:Ideal A) (x:M),f x∈I • T → ∃y∈multiples I M,f y=a • f x

omit [IsDomain A] in
theorem separate (I:Ideal A) (v:N) (T:Submodule A N) {x:N}
    (h:x∈I • (Submodule.span A {v} ⊔ T)) : ∃a∈I,∃y∈I • T,x=a • v+y := by
  refine Submodule.smul_induction_on h ?_ ?_
  · intro a ha z hz
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨a*b,I.mul_mem_right _ ha,_,Submodule.smul_mem_smul ha hw,by rw [smul_add,mul_smul]⟩
  rintro x y ⟨a,ha,z,hz,rfl⟩ ⟨b,hb,w,hw,rfl⟩
  exact ⟨a+b,I.add_mem ha hb,_,(I • T).add_mem hz hw,by rw [add_smul];abel⟩

theorem extend (v:N) (T:Submodule A N) (a:A) (ha:a≠0) (t:Solves f T a) :
    ∃b:A,b≠0 ∧ Solves f (Submodule.span A {v} ⊔ T) b := by
  by_cases e:∃(x:M) (b:A),b≠0 ∧ f x-b • v∈T
  · obtain ⟨w,b,hb,hw⟩ := e
    refine ⟨a*b,mul_ne_zero ha hb,fun I x hx => ?_⟩
    obtain ⟨c,hc,y,hy,d⟩ := separate I v T hx
    have eqn : f (b • x-c • w)=b • y-c • (f w-b • v) := by
      rw [map_sub,map_smul,map_smul,d,smul_add,smul_sub,smul_comm b c];abel
    have z : f (b • x-c • w)∈I • T := by
      rw [eqn]
      exact (I • T).sub_mem ((I • T).smul_mem b hy) (Submodule.smul_mem_smul hc hw)
    obtain ⟨u,hu,hu'⟩ := t I _ z
    refine ⟨u+(a*c) • w,(multiples I M).add_mem hu (Submodule.smul_mem_smul (I.mul_mem_left _ hc)
      Submodule.mem_top),?_⟩
    rw [map_add,hu',map_sub,map_smul,map_smul,map_smul,mul_smul,mul_smul,smul_sub,sub_add_cancel]
  refine ⟨a,ha,fun I x hx => ?_⟩
  obtain ⟨c,hc,y,hy,d⟩ := separate I v T hx
  have z : c=0 := by
    by_contra n
    exact e ⟨x,c,n,by rw [d,add_sub_cancel_left];exact Submodule.smul_le_right hy⟩
  apply t
  rwa [d,z,zero_smul,zero_add]

theorem window (s:Finset N) : ∃a:A,a≠0 ∧ Solves f (Submodule.span A (s:Set N)) a := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,one_ne_zero,fun I x hx => ⟨0,Submodule.zero_mem _,?_⟩⟩
    rw [map_zero,one_smul]
    symm
    simpa using hx
  | insert v s _ ih =>
    rw [Finset.coe_insert,Submodule.span_insert]
    obtain ⟨a,h,q⟩ := ih
    exact extend f v _ a h q

end SharpPeriods.DeligneLift


end

/-! ## Lifting a kernel after specializing at a very general point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLift
variable {A M N:Type} [CommRing A] [IsDomain A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (f:M→ₗ[A]N)

def Small (A N:Type) [CommRing A] [AddCommGroup N] [Module A N] :=
  ∃s:Set N,s.Countable ∧ Submodule.span A s=⊤

variable (s:Set N)
abbrev chunk (t:Finset s) : Submodule A N := Submodule.span A (t.image Subtype.val : Finset N)

omit [IsDomain A] in
theorem mono {t u:Finset s} (h:t⊆u) : chunk (A:=A) s t ≤ chunk s u :=
  Submodule.span_mono (Finset.image_subset_image h)
omit [IsDomain A] in
theorem support {z:N} (e:z∈Submodule.span A s) : ∃t:Finset s,z∈chunk (A:=A) s t := by
  induction e using Submodule.span_induction with
  | mem z hz => exact ⟨{⟨z,hz⟩},Submodule.subset_span (by simp)⟩
  | zero => exact ⟨∅,Submodule.zero_mem _⟩
  | add x y _ _ u v =>
    obtain ⟨t,ht⟩ := u
    obtain ⟨b,hb⟩ := v
    exact ⟨t∪b,Submodule.add_mem _ (mono s Finset.subset_union_left ht) (mono s Finset.subset_union_right hb)⟩
  | smul c x _ u =>
    obtain ⟨t,ht⟩ := u
    exact ⟨t,Submodule.smul_mem _ c ht⟩

omit [IsDomain A] in
theorem supports (I:Ideal A) {z:N} (e:z∈I • Submodule.span A s) : ∃t:Finset s,z∈I • chunk (A:=A) s t := by
  refine Submodule.smul_induction_on e ?_ ?_
  · intro c hc z hz
    obtain ⟨t,ht⟩ := support s hz
    exact ⟨t,Submodule.smul_mem_smul hc ht⟩
  rintro x y ⟨t,ht⟩ ⟨b,hb⟩
  refine ⟨t∪b,Submodule.add_mem _ ?_ ?_⟩
  · exact Submodule.smul_mono le_rfl (mono s Finset.subset_union_left) ht
  exact Submodule.smul_mono le_rfl (mono s Finset.subset_union_right) hb

def Lifts (I:Ideal A) := ∀x:M,f x∈multiples I N → ∃(a:A) (y:M),a∉I ∧ f y=0 ∧ a • x-y∈multiples I M

theorem avoid (t:Small A N) : ∃u:Set A,u.Countable ∧ 0∉u ∧ ∀I:Ideal A,Disjoint u I → Lifts f I := by
  obtain ⟨s,h,q⟩ := t
  have := h.to_subtype
  choose a ha hg using fun t:Finset s => window f (t.image Subtype.val)
  refine ⟨range a,countable_range _,by rintro ⟨i,e⟩;exact ha i e,fun I d x hx => ?_⟩
  obtain ⟨t,ht⟩ := supports s I (show f x∈I • Submodule.span A s by rw [q];exact hx)
  obtain ⟨v,hv,e⟩ := hg t I x ht
  exact ⟨a t,a t • x-v,Set.disjoint_left.mp d (mem_range_self t),by rw [map_sub,map_smul,e,sub_self],
    by rwa [sub_sub_cancel]⟩

end SharpPeriods.DeligneLift


end

/-! ## Simultaneous lifting of countably many kernels -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLift
variable {A M N:Type} [CommRing A] [IsDomain A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (f:M→ₗ[A]N)

variable {ι:Type} [Countable ι] (K:Type) [Field K] [Algebra K A]
    (U V:ι→Type) [∀i,AddCommGroup (U i)] [∀i,AddCommGroup (V i)]
    [∀i,Module A (U i)] [∀i,Module A (V i)] (g:∀i,U i→ₗ[A]V i)

theorem common [Uncountable K] [IsAlgClosed K] [Algebra.FiniteType K A]
    (h:∀i,Small A (V i)) (s:Set A) (t:s.Countable) (e:0∉s) :
    ∃x:A→ₐ[K]K,(∀a∈s,x a≠0) ∧ ∀i,Lifts (g i) (RingHom.ker x) := by
  choose v hv a b using fun i => avoid (g i) (h i)
  obtain ⟨x,hx⟩ := VeryGeneral.avoid (K:=K) (s∪⋃i,v i) (t.union (countable_iUnion hv)) (by
    rintro (u|w)
    · exact e u
    obtain ⟨i,hi⟩ := mem_iUnion.mp w
    exact a i hi)
  exact ⟨x,fun y hy => hx y (Or.inl hy),
    fun i => b i _ (Set.disjoint_left.mpr fun _ hy => hx _ (Or.inr (mem_iUnion.mpr ⟨i,hy⟩)))⟩

structure Claims : Prop where
  uniform : ∀ {A M N:Type} [CommRing A] [IsDomain A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (f:M→ₗ[A]N), Small A N →
    ∃u:Set A,u.Countable ∧ 0∉u ∧ ∀I:Ideal A,Disjoint u I → Lifts f I
  simultaneous : ∀{A:Type} [CommRing A] [IsDomain A] {ι:Type} [Countable ι]
    (K:Type) [Field K] [Algebra K A] (U V:ι→Type) [∀i,AddCommGroup (U i)] [∀i,AddCommGroup (V i)]
    [∀i,Module A (U i)] [∀i,Module A (V i)] (g:∀i,U i→ₗ[A]V i)
    [Uncountable K] [IsAlgClosed K] [Algebra.FiniteType K A],
    (∀i,Small A (V i)) → ∀s:Set A,s.Countable → 0∉s →
    ∃x:A→ₐ[K]K,(∀a∈s,x a≠0) ∧ ∀i,Lifts (g i) (RingHom.ker x)
theorem verified : Claims := ⟨@avoid,@common⟩

end SharpPeriods.DeligneLift
