module

public import PeriodDeligneTransport

@[expose] public section

/-! # Integral contraction of chains supported at discrete points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteMarks
open RelativeBetti IntegralChains Descent DeligneExcision Cycles CategoryTheory
variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

def const (n : ℕ) (x : X) : Chain X n := atom (ContinuousMap.const _ x)
def rise (X : Type) [TopologicalSpace X] (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n+1) :=
  Finsupp.linearCombination ℤ fun σ => const (n+1) (σ (Classical.arbitrary _))

def sign (n : ℕ) : ℤ := ∑i:Fin n,(-1:ℤ)^i.val
theorem add (n : ℕ) : sign (n+1)+sign n=1 := by
  unfold sign
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg_one,Finset.sum_neg_distrib]
  abel

theorem up (x : X) : rise X n (const n x)=const (n+1) x := by
  simp [rise,const,atom]

theorem lower (x : X) : boundary X n (const (n+1) x)=sign (n+2) • const n x := by
  rw [const,bdry_atom,sign,Finset.sum_smul]
  rfl

theorem supported [DiscreteTopology A] : L A n=Submodule.span ℤ (const n '' A) := by
  rw [Descent.supported,supports,Finsupp.supported_eq_span_single]
  congr 1
  ext v
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    let t : C(Chains.Delta n,A) := ⟨fun i => ⟨σ i,hσ i⟩,σ.continuous.subtype_mk _⟩
    let x := σ (Classical.arbitrary _)
    have e : σ=ContinuousMap.const _ x := ContinuousMap.ext fun i =>
      congrArg Subtype.val (PreconnectedSpace.constant inferInstance t.continuous)
    exact ⟨x,hσ _,congrArg atom e.symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨ContinuousMap.const _ x,fun _ => hx,rfl⟩

theorem above [DiscreteTopology A] (c : Chain X n) (h : c∈L A n) :
    rise X n c∈L A (n+1) := by
  rw [supported] at h ⊢
  refine (show Submodule.span _ _ ≤ (Submodule.span _ _).comap (rise X n) from
    Submodule.span_le.mpr ?_) h
  rintro _ ⟨x,hx,rfl⟩
  change rise X n _∈Submodule.span _ _
  rw [up]
  exact Submodule.subset_span ⟨x,hx,rfl⟩

theorem exact' [DiscreteTopology B] (c : Chain X (n+1)) (h : c∈L B (n+1)) :
    boundary X (n+1) (rise X (n+1) c) + rise X n (boundary X n c)=c := by
  rw [supported] at h
  induction h using Submodule.span_induction with
  | mem c h =>
    obtain ⟨x,_,rfl⟩ := h
    rw [up,lower,lower,map_smul,up,← add_smul,add,one_smul]
  | zero => simp
  | add a b _ _ e g => rw [map_add,map_add,map_add,map_add,add_add_add_comm,e,g]
  | smul r a _ e => rw [map_smul,map_smul,map_smul,map_smul,← smul_add,e]

theorem removes [DiscreteTopology A] [DiscreteTopology B] {c : Chain X (n+1)}
    (h : c∈L B (n+1)) (e : boundary X n c∈L A n) :
    ∃ t∈L B (n+2),c-boundary X (n+1) t∈L A (n+1) := by
  refine ⟨rise X (n+1) c,above c h,?_⟩
  rw [sub_eq_iff_eq_add'.mpr (exact' c h).symm]
  exact above _ e

end SharpPeriods.DeligneFiniteMarks


end

/-! ## Enlarging a discrete marking on a topological pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteMarks
open RelativeBetti IntegralChains Descent DeligneExcision Cycles CategoryTheory
variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

def arrow (h : A⊆B) : pair A ⟶ pair B := move (ContinuousMap.id X) h

theorem identity (c : Chain X n) : mapping (ContinuousMap.id X) n c=c := by
  apply IntegralChains.injective
  rw [mapping_eq,Chains.mapping_id]

theorem xmove (h : A⊆B) (c : cycle (pair A) n) :
    (moved n (arrow h) c).val=c.val := identity (show Chain X n from c.val)

variable (h : A⊆B) [DiscreteTopology A] [DiscreteTopology B]

theorem lower_null {c : Chain X (n+1)} (e : boundary X n c∈L A _) (t : Reduces univ B c 0) :
    Reduces univ A c 0 := by
  obtain ⟨u,hu⟩ := (null_iff _).mp t
  obtain ⟨v,_,hv⟩ := removes (A:=A) hu (by rwa [map_sub,squared,sub_zero])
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
  exact (zero_iff x).mpr (lower_null (A:=A) x.prop e)

theorem onto (n : ℕ)
    (p : ∀c:Chain X (n+1),boundary X n c∈L B n →
      ∃v∈L B (n+1),boundary X n (c-v)∈L A n) :
    IsIso ((RelativeBetti.integral (n+1)).map (arrow h)) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(ModuleCat.mono_iff_injective _).mp (mono h n),?_⟩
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
  refine onto h (n+1) (fun c hc => ?_)
  obtain ⟨v,hv,ht⟩ := removes (A:=A) hc (by rw [squared];exact (L A _).zero_mem)
  exact ⟨v,hv,by rwa [map_sub]⟩

end SharpPeriods.DeligneFiniteMarks


end

/-! ## Absolute and relative cohomology with at most one mark -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteMarks
open RelativeBetti IntegralChains Descent DeligneExcision Cycles CategoryTheory
variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

def aug (X : Type) [TopologicalSpace X] : Chain X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => 1)

theorem vanish (c : Chain X 1) : aug X (boundary X 0 c)=0 := by
  have e : (aug X).comp (boundary X 0)=0 := by
    apply ext_atoms
    intro σ
    rw [LinearMap.comp_apply,bdry_atom,Fin.sum_univ_two,map_add,map_smul,map_smul]
    simp [atom,aug]
  exact DFunLike.congr_fun e c

theorem at_one [DiscreteTopology B] (x : X) (hx : B⊆{x}) {c : Chain X 0} (h : c∈L B 0) :
    aug X c • const 0 x=c := by
  rw [supported] at h
  induction h using Submodule.span_induction with
  | mem c h =>
    obtain ⟨y,hy,rfl⟩ := h
    simp [const,aug,atom,mem_singleton_iff.mp (hx hy)]
  | zero => simp
  | add a b _ _ t u => rw [map_add,add_smul,t,u]
  | smul c _ _ t => rw [map_smul,smul_eq_mul,mul_smul,t]

theorem one (h : A⊆B) (e : B.Subsingleton) : IsIso ((RelativeBetti.integral 1).map (arrow h)) := by
  have : Subsingleton B := ⟨fun x y => Subtype.ext (e x.prop y.prop)⟩
  have : Subsingleton A := ⟨fun x y => Subtype.ext (e (h x.prop) (h y.prop))⟩
  refine onto h 0 fun c hc => ?_
  have p : boundary X 0 c=0 := by
    rcases B.eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [supported,he,image_empty,Submodule.span_empty] at hc
      exact hc
    rw [← at_one x (fun _ hy => e hy hx) hc,vanish,zero_smul]
  exact ⟨0,(L B _).zero_mem,by rw [sub_zero,p];exact (L A _).zero_mem⟩

end SharpPeriods.DeligneFiniteMarks


end

/-! ## Surjectivity on actual degree-one cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteMarks
open RelativeBetti IntegralChains Descent DeligneExcision Cycles CategoryTheory
variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

theorem complex_mono {T V : TopPair.{0}} {f : T ⟶ V} {k : ℕ}
    (s : Mono ((RelativeBetti.integral k).map f)) : Mono ((Transport.singular k).map f) := by
  have _ := s
  have e : (Transport.singular k).map f =
      (change k).inv.app T ≫ RelativeBetti.extend.map ((RelativeBetti.integral k).map f) ≫ (change k).hom.app V :=
    calc
    _ = (change k).inv.app T ≫ (change k).hom.app T ≫ (Transport.singular k).map f := by simp
    _ = _ := congrArg _ ((change k).hom.naturality f).symm
  rw [e]
  infer_instance

theorem surjective (h : A⊆B) [DiscreteTopology A] [DiscreteTopology B] :
    Surjective (RelativeBetti.pull 1 (arrow h)) :=
  LinearMap.dualMap_surjective_of_injective ((ModuleCat.mono_iff_injective _).mp (complex_mono (mono h 0)))

structure Claims : Prop where
  mono : ∀ {X : Type} [TopologicalSpace X] {A B : Set X} (h : A⊆B) [DiscreteTopology A] [DiscreteTopology B],
    Mono ((RelativeBetti.integral 1).map (arrow h)) ∧ Surjective (RelativeBetti.pull 1 (arrow h))
  iso : ∀ {X : Type} [TopologicalSpace X] {A B : Set X} (h : A⊆B) [DiscreteTopology A] [DiscreteTopology B]
    (n : ℕ), IsIso ((RelativeBetti.integral (n+2)).map (arrow h))
  one : ∀ {X : Type} [TopologicalSpace X] {A B : Set X} (h : A⊆B), B.Subsingleton →
    IsIso ((RelativeBetti.integral 1).map (arrow h))

theorem verified : Claims := ⟨fun h _ _ => ⟨mono h 0,surjective h⟩,@iso,@one⟩

end SharpPeriods.DeligneFiniteMarks
