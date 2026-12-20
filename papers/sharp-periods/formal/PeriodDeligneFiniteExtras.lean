module

public import PeriodDeligneFiniteMarks

@[expose] public section

/-! # A closed marking and finitely many new points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteExtras
open RelativeBetti IntegralChains Descent DeligneExcision Cycles CategoryTheory
variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

open DeligneFiniteMarks (arrow xmove complex_mono)
theorem pieces (a:IsClosed A) (b:IsClosed B) (d:Disjoint A B) (n:ℕ) :
    L (A∪B) n=L A n ⊔ L B n := by
  rw [supported,supported,supported]
  unfold supports
  rw [←Finsupp.supported_union]
  congr 1
  ext z
  change (∀x,z x∈A∪B) ↔ (∀x,z x∈A) ∨ (∀x,z x∈B)
  constructor
  · intro h
    by_contra! s
    obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := s
    obtain ⟨x,_,t,u⟩ := isPreconnected_closed_iff.mp (isPreconnected_range z.continuous) A B a b
      (range_subset_iff.mpr h) ⟨z w,mem_range_self w,(h w).resolve_right hw⟩ ⟨z v,mem_range_self v,(h v).resolve_left hv⟩
    exact Set.disjoint_left.mp d t u
  rintro (h|h) x
  · exact .inl (h x)
  exact .inr (h x)

theorem disjoint (d:Disjoint A B) (n:ℕ) : Disjoint (L A n) (L B n) := by
  rw [disjoint_iff_inf_le,supported,supported]
  unfold supports
  rw [←Finsupp.supported_inter]
  have e:Chains.within A n ∩ Chains.within B n=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z h
    let p := Classical.arbitrary (Chains.Delta n)
    exact Set.disjoint_left.mp d (h.1 p) (h.2 p)
  rw [e,Finsupp.supported_empty]

theorem bdry {c:Chain X (n+1)} (h:c∈L A (n+1)) : boundary X n c∈L A n := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨boundary A n x,by apply IntegralChains.injective;rw [mapping_eq,bdry_eq,bdry_eq,mapping_eq,Chains.boundary_mapping]⟩

end SharpPeriods.DeligneFiniteExtras


end

/-! ## Homology injects after an arbitrary finite enlargement -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteExtras
open RelativeBetti IntegralChains Descent DeligneExcision Cycles CategoryTheory
variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

open DeligneFiniteMarks (arrow xmove complex_mono)
variable [T1Space X] (h:A⊆B) (a:IsClosed A) (u:(B \ A).Finite)
include h a u
theorem removes {c:Chain X (n+1)} (p:c∈L B (n+1)) (e:boundary X n c∈L A n) :
    ∃t∈L B (n+2),c-boundary X (n+1) t∈L A (n+1) := by
  let C := B \ A
  have : Finite C := u.to_subtype
  have d : Disjoint A C := Set.disjoint_left.mpr fun _ v w => w.2 v
  have eqn:B=A∪C := (union_sdiff_cancel h).symm
  rw [eqn,pieces a u.isClosed d] at p
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp p
  have t : boundary X n y=0 := by
    apply (Submodule.disjoint_def.mp (disjoint d n)) _ _ (in_bdry hy)
    rw [map_add] at e
    exact ((L A n).add_mem_iff_right (in_bdry hx)).mp e
  refine ⟨DeligneFiniteMarks.rise _ _ y,?_,?_⟩
  · rw [eqn,pieces a u.isClosed d]
    exact Submodule.mem_sup_right (DeligneFiniteMarks.above y hy)
  have b := DeligneFiniteMarks.exact' y hy
  rw [t,map_zero,add_zero] at b
  rwa [b,add_sub_cancel_right]

end SharpPeriods.DeligneFiniteExtras


end

/-! ## Isomorphism from degree two onwards -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteExtras
open RelativeBetti IntegralChains Descent DeligneExcision Cycles CategoryTheory
variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

open DeligneFiniteMarks (arrow xmove complex_mono)
variable [T1Space X] (h:A⊆B) (a:IsClosed A) (t₀:(B \ A).Finite)
include h a t₀
theorem lower_null {c : Chain X (n+1)} (e : boundary X n c∈L A _) (t : Reduces univ B c 0) :
    Reduces univ A c 0 := by
  obtain ⟨u,hu⟩ := (null_iff _).mp t
  obtain ⟨v,_,hv⟩ := removes h a t₀ hu (by rwa [map_sub,squared,sub_zero])
  exact (null_iff _).mpr ⟨u+v,by rwa [map_add,sub_add_eq_sub_sub]⟩

theorem mono (n : ℕ) : Mono ((RelativeBetti.integral (n+1)).map (arrow h)) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨x,rfl⟩ := DeligneExcision.onto (pair A) (n+1) z
  change (RelativeBetti.integral (n+1)).map (arrow h) _=0 at hz
  rw [← natural (n+1) (arrow h) x] at hz
  have e := (zero_iff _).mp hz
  rw [xmove] at e
  exact (zero_iff x).mpr (lower_null h a t₀ x.prop e)

theorem onto (n : ℕ)
    (p : ∀c:Chain X (n+1),boundary X n c∈L B n →
      ∃v∈L B (n+1),boundary X n (c-v)∈L A n) :
    IsIso ((RelativeBetti.integral (n+1)).map (arrow h)) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(ModuleCat.mono_iff_injective _).mp (mono h a t₀ n),?_⟩
  intro z
  obtain ⟨y,rfl⟩ := DeligneExcision.onto (pair B) (n+1) z
  let c : Chain X (n+1) := y.val
  obtain ⟨v,hv,t⟩ := p c y.prop
  let a : cycle (pair A) (n+1) := ⟨c-v,t⟩
  refine ⟨cl _ _ a,(natural _ _ a).symm.trans ((same y (moved _ (arrow h) a)).mpr ?_).symm⟩
  rw [xmove]
  change Reduces univ B c (c-v)
  exact ⟨0,in_all _,by rwa [map_zero,sub_zero,sub_sub_cancel]⟩

theorem iso (n : ℕ) : IsIso ((RelativeBetti.integral (n+2)).map (arrow h)) := by
  refine onto h a t₀ (n+1) (fun c hc => ?_)
  obtain ⟨v,hv,ht⟩ := removes h a t₀ hc (by rw [squared];exact (L A _).zero_mem)
  exact ⟨v,hv,by rwa [map_sub]⟩

theorem surjective (k:ℕ) : Surjective (RelativeBetti.pull (k+1) (arrow h)) :=
  LinearMap.dualMap_surjective_of_injective ((ModuleCat.mono_iff_injective _).mp (complex_mono (mono h a t₀ k)))

end SharpPeriods.DeligneFiniteExtras


end

/-! ## Dual and integral conclusions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteExtras
open RelativeBetti IntegralChains Descent DeligneExcision Cycles CategoryTheory
variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

open DeligneFiniteMarks (arrow xmove complex_mono)
structure Claims : Prop where
  extra : ∀(X:Type) [TopologicalSpace X] [T1Space X] (A B:Set X) (h:A⊆B), IsClosed A →
    (B \ A).Finite → ∀k, Surjective (RelativeBetti.pull (k+1) (arrow h)) ∧
      IsIso ((RelativeBetti.integral (k+2)).map (arrow h))
theorem verified : Claims := ⟨fun _ _ _ _ _ h a t k => ⟨surjective h a t k,iso h a t k⟩⟩
end SharpPeriods.DeligneFiniteExtras
