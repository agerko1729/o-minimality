module

public import PeriodDeligneFiniteModification

@[expose] public section

/-! # Linear algebra of a split integral comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMixedProduct
open Hodge RationalHodge DeligneGeometry
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] {T:ι→Type}
  [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)]
  (e:V≃ₗ[ℂ](∀i,T i)) {L:Set V} {K:∀i,Set (T i)}
  (v:Full L) (U:∀i,Mixed (K i))
def Exact := ∀x,x∈L ↔ ∀i,e x i∈K i
abbrev project (i:ι) : V→ₗ[ℂ]T i := (LinearMap.proj i).comp e.toLinearMap
abbrev insert (i:ι) : T i→ₗ[ℂ]V := e.symm.toLinearMap.comp (LinearMap.single ℂ T i)
def prod (P:∀i,Submodule ℂ (T i)) : Submodule ℂ V where
  carrier := {x|∀i,e x i∈P i}
  zero_mem' i := by rw [map_zero];exact (P i).zero_mem
  add_mem' h g i := by rw [map_add];exact (P i).add_mem (h i) (g i)
  smul_mem' a x h i := by rw [map_smul];exact (P i).smul_mem _ (h i)

variable (P Q:∀i,Submodule ℂ (T i))
theorem mono (h:∀i,P i≤Q i) : prod e P≤prod e Q := fun _ t i => h i (t i)
theorem inf_eq : prod e P⊓prod e Q=prod e (fun i => P i⊓Q i) := by
  ext x
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
theorem sup_eq : prod e P⊔prod e Q=prod e (fun i => P i⊔Q i) := by
  refine le_antisymm (sup_le (mono e _ _ (fun _ => le_sup_left)) (mono e _ _ (fun _ => le_sup_right))) ?_
  intro x h
  choose y p z q t using fun i => Submodule.mem_sup.mp (h i)
  refine Submodule.mem_sup.mpr ⟨e.symm y,?_,e.symm z,?_,e.injective ?_⟩
  · intro i;rw [e.apply_symm_apply];exact p i
  · intro i;rw [e.apply_symm_apply];exact q i
  rw [map_add,e.apply_symm_apply,e.apply_symm_apply]
  exact funext t
theorem top' (a:∀i,P i=⊤) : prod e P=⊤ := by
  apply top_unique;intro x _ i;rw [a i];trivial
theorem bot' (a:∀i,P i=⊥) : prod e P=⊥ := by
  apply bot_unique;intro x t
  change x=0;apply e.injective;rw [map_zero];funext i
  exact (a i).le (t i)

theorem in_prod (i:ι) (x:T i) (h:x∈P i) : insert e i x∈prod e P := by
  intro j
  change e (e.symm (Pi.single i x)) j∈P j
  rw [e.apply_symm_apply]
  by_cases p:j=i
  · subst j;simpa using h
  simp [p]

end SharpPeriods.DeligneMixedProduct


end

/-! ## Rationality and opposition -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMixedProduct
open Hodge RationalHodge DeligneGeometry
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] {T:ι→Type}
  [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)]
  (e:V≃ₗ[ℂ](∀i,T i)) {L:Set V} {K:∀i,Set (T i)}
  (v:Full L) (U:∀i,Mixed (K i))
variable (t:Exact e (L:=L) (K:=K))
include v in
theorem zero : (0:V)∈L := by
  obtain ⟨n,f,rfl⟩ := v
  exact ⟨0,by change f (intVector 0)=0;rw [show intVector (0:Fin n→ℤ)=0 by ext;simp [intVector],map_zero]⟩

include t U in
theorem inserts (i:ι) : MapsTo (insert e i) (K i) L := by
  intro x h
  apply (t _).mpr
  intro j
  change e (e.symm (Pi.single i x)) j∈K j
  rw [e.apply_symm_apply]
  by_cases p:j=i
  · subst j;simpa using h
  rw [Pi.single_eq_of_ne p];exact zero (U j).full

include t U in
theorem rational [Finite ι] (P:∀i,Submodule ℂ (T i)) (s:∀i,Rational (K i) (P i)) :
    Rational L (prod e P) := by
  let _ := Fintype.ofFinite ι
  let f (i) : P i→ₗ[ℂ]prod e P := (insert e i).restrict (fun x h => in_prod e P i x h)
  let W := Submodule.span ℂ (within L (prod e P))
  have a (i:ι) : ⊤≤W.comap (f i) := by
    rw [←s i]
    exact Submodule.span_le.mpr (fun _ b => Submodule.subset_span (inserts e U t i b))
  refine top_unique fun x _ => ?_
  let y (i:ι) : P i := ⟨e x.val i,x.prop i⟩
  have h:∑i,f i (y i)=x := by
    apply Subtype.ext;rw [Submodule.coe_sum]
    change ∑i,e.symm (Pi.single i (e x.val i))=x.val
    rw [←map_sum,Finset.univ_sum_single,e.symm_apply_apply]
  rw [←h]
  exact W.sum_mem fun i _ => a i (show y i∈⊤ from trivial)

abbrev weight (n:ℤ) := prod e fun i => (U i).W n
abbrev hodge (n:ℤ) := prod e fun i => (U i).F n
theorem up : Monotone (weight e U) := fun _ _ h => mono e _ _ fun i => (U i).up h
theorem down : Antitone (hodge e U) := fun _ _ h => mono e _ _ fun i => (U i).down h
def flags := (Deligne.Conjugation.lattice v).flags (hodge e U) (down e U)

include t in
theorem flag (s:Bool) (p:ℤ) : (flags e v U).flag s p=prod e (fun i => (U i).flags.flag s p) := by
  cases s
  · rfl
  ext x
  change (∀i,e (conjugate v x) i∈(U i).F p) ↔ (∀i,conjugate (U i).full (e x i)∈(U i).F p)
  have h (i) : conjugate (U i).full (e x i)=e (conjugate v x) i :=
    RationalHodge.natural v (U i).full (project e i) (fun z b => integral _ ((t z).mp b i)) x
  simp only [h]
include t in
theorem opposition (n:ℤ) : Opposed (flags e v U) (weight e U) n := by
  constructor
  · intro s p
    simp only [flag e v U t,weight,inf_eq,sup_eq]
    exact mono e _ _ fun i => ((U i).opposed n).spans s p
  intro s p x hx y hy a
  rw [flag e v U t,weight,inf_eq] at hx hy
  intro i
  refine ((U i).opposed n).disjoint s p _ (hx i) _ (hy i) ?_
  have w:=a i
  rwa [map_add] at w

end SharpPeriods.DeligneMixedProduct


end

/-! ## Integral direct products of finitely many mixed Hodge structures -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMixedProduct
open Hodge RationalHodge DeligneGeometry
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] {T:ι→Type}
  [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)]
  (e:V≃ₗ[ℂ](∀i,T i)) {L:Set V} {K:∀i,Set (T i)}
  (v:Full L) (U:∀i,Mixed (K i))
variable [Finite ι] (t:Exact e (L:=L) (K:=K))
def mixed : Mixed L where
  full := v
  W := weight e U
  F := hodge e U
  up := up e U
  down := down e U
  bounds := by
    choose a r using fun i => (U i).bounds.1
    choose b s using fun i => (U i).bounds.2
    obtain ⟨x,h⟩ := (finite_range a).bddBelow
    obtain ⟨y,q⟩ := (finite_range b).bddAbove
    exact ⟨⟨x,bot' e _ fun i => bot_unique (((U i).up (h (mem_range_self i))).trans_eq (r i))⟩,
           ⟨y,top' e _ fun i => top_unique ((s i).ge.trans ((U i).up (q (mem_range_self i))))⟩⟩
  ends := by
    choose a r using fun i => (U i).ends.1
    choose b s using fun i => (U i).ends.2
    obtain ⟨x,h⟩ := (finite_range a).bddBelow
    obtain ⟨y,q⟩ := (finite_range b).bddAbove
    exact ⟨⟨x,top' e _ fun i => top_unique ((r i).ge.trans ((U i).down (h (mem_range_self i))))⟩,
           ⟨y,bot' e _ fun i => bot_unique (((U i).down (q (mem_range_self i))).trans_eq (s i))⟩⟩
  rational n := rational e U t _ (fun i => (U i).rational n)
  opposed := opposition e v U t

theorem maps (i:ι) : (mixed e v U t).Maps (U i) (project e i) :=
  ⟨fun x b => integral _ ((t x).mp b i),fun _ _ h => h i,fun _ _ h => h i⟩
theorem effective (h:∀i,DeligneEffective.Effective (U i)) : DeligneEffective.Effective (mixed e v U t) :=
  ⟨bot' e _ (fun i => (h i).negative),top' e _ (fun i => (h i).zero)⟩
theorem unique (D:Mixed L) (h:∀i,D.Maps (U i) (project e i)) : D=mixed e v U t := by
  have a : D.Maps (mixed e v U t) LinearMap.id :=
    ⟨fun _ z => integral _ z,fun n _ z i => (h i).weight n z,fun n _ z i => (h i).hodge n z⟩
  exact DeligneTransport.common LinearMap.id injective_id a ⟨fun _ z => integral _ z,fun _ => le_rfl,fun _ => le_rfl⟩

structure Claims : Prop where
  product : ∀(V ι:Type) [AddCommGroup V] [Module ℂ V] [Finite ι] (T:ι→Type)
    [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)]
    (e:V≃ₗ[ℂ](∀i,T i)) (L:Set V) (K:∀i,Set (T i)) (_:Full L) (U:∀i,Mixed (K i)),
    Exact e (L:=L) (K:=K) → ∃!S:Mixed L,∀i,S.Maps (U i) (project e i)
theorem verified : Claims := ⟨fun _ _ _ _ _ _ _ _ e _ _ v U t =>
  ⟨mixed e v U t,maps e v U t,unique e v U t⟩⟩
end SharpPeriods.DeligneMixedProduct
