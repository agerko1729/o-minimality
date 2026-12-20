module

public import PeriodDeligneCurvePeriods

@[expose] public section

/-! # Adding one point to each component missing the marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnpointedCover
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open DeligneClosedSupports (Algebraic)
open DeligneExceptional (pair projection pre enlarge pull_comp)
open DeligneMarked (Mark arrow)
open DeligneTerms (continuousMap)
open DeligneExcision (UniqueAway)
variable {X:Space} {M:Mark X} {ι:Type} {U:ι→Space}
    (f:∀i,U i⟶X)
abbrev joint := DeligneClosedCover.combine (fun i => continuousMap (f i))
abbrev marked (i:ι) (M:Mark X) := pre (f i) M
structure Ready (M:Mark X) : Prop where
  each : ∀i,Nonempty (Point (U i))
  closed : ∀i,IsClosedMap (along (f i))
  outside : UniqueAway (joint f) M

variable {f} (r:Ready f M)
abbrev base (i:ι) := (r.each i).some
abbrev selected (i:ι) := along (f i) (base r i)
abbrev extra := selected r '' {i|marked f i M=∅}
abbrev bigger := M∪extra r
abbrev larger : M⊆bigger r := subset_union_left
abbrev grow (i:ι) : marked f i M⊆marked f i (bigger r) := preimage_mono (larger r)
theorem agree (i:ι) :
    marked f i (bigger r)=if marked f i M=∅ then {base r i} else marked f i M := by
  have unique (x:Point (U i)) (z:along (f i) x∈extra r) : marked f i M=∅ ∧ x=base r i := by
    obtain ⟨j,h,e⟩ := z
    have d:selected r j∉M := by
      change base r j∉marked f j M
      rw [show marked f j M=∅ from h];simp
    have o := (r.outside (selected r j) d).unique (y₁:=⟨i,x⟩) (y₂:=⟨j,base r j⟩) e.symm rfl
    have u:i=j := congrArg Sigma.fst o
    subst j
    exact ⟨h,eq_of_heq (Sigma.mk.inj o).2⟩
  by_cases h:marked f i M=∅
  · rw [ite_eq_left h]
    apply Subset.antisymm _ (singleton_subset_iff.mpr (.inr ⟨i,h,rfl⟩))
    intro x q
    exact (unique x (q.resolve_left (show x∉marked f i M by rw [h];simp))).2
  rw [ite_eq_right h]
  exact Subset.antisymm (fun x q => q.resolve_right (fun z => h (unique x z).1)) (grow r i)

theorem finite [Finite ι] : (extra r).Finite := (toFinite _).image _
theorem difference [Finite ι] : (bigger r \ M).Finite :=
  (finite r).subset fun _ s => s.1.resolve_left s.2

end SharpPeriods.DeligneUnpointedCover


end

/-! ## Excision without marked basepoints on the individual pieces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnpointedCover
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open DeligneClosedSupports (Algebraic)
open DeligneExceptional (pair projection pre enlarge pull_comp)
open DeligneMarked (Mark arrow)
open DeligneTerms (continuousMap)
open DeligneExcision (UniqueAway)
variable {X:Space} {M:Mark X} {ι:Type} {U:ι→Space}
    (f:∀i,U i⟶X)
variable [Finite ι] [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [CompactSpace X.left]
    [∀i,LocallyOfFiniteType (U i).hom] [∀i,IsSeparated (U i).hom] [∀i,CompactSpace (U i).left]
    {f} (m:Algebraic M) (r:Ready f M)
include m in
theorem ready : DeligneClosedCover.Ready (fun i => continuousMap (f i)) (bigger r) := by
  have q:=m.union (DeligneClosedSupports.finite (finite r))
  refine ⟨r.closed,fun x h => r.outside x (fun z => h (.inl z)),q.closed,q.retract,fun i => ?_,
    fun i => (q.pull _).retract⟩
  change (marked f i (bigger r)).Nonempty
  rw [agree]
  split
  · exact singleton_nonempty _
  exact nonempty_iff_ne_empty.mpr ‹_›

omit [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [CompactSpace X.left] in
theorem same {A B:Mark X} (h:A⊆B) (e:B=A) (k:ℕ) : IsIso ((integral k).map (enlarge h)) := by
  subst B
  rw [show enlarge h=𝟙 _ by apply Cycles.Transport.pair_ext;rfl]
  infer_instance

omit [Finite ι] [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [CompactSpace X.left]
  [∀i,LocallyOfFiniteType (U i).hom] [∀i,CompactSpace (U i).left] in
theorem each (i:ι) (k:ℕ) : Bijective (pull (k+1) (enlarge (grow r i))) := by
  apply Local.bijective_pull
  by_cases h:marked f i M=∅
  · have t : (marked f i (bigger r)).Subsingleton := by rw [agree,ite_eq_left h];simp
    have := DeligneModification.hausdorff (U i)
    have := t.finite.to_subtype
    have := (t.finite.subset (grow r i)).to_subtype
    cases k with
    | zero => exact DeligneFiniteMarks.one _ t
    | succ k => exact DeligneFiniteMarks.iso _ k
  apply same
  rw [agree,ite_eq_right h]

end SharpPeriods.DeligneUnpointedCover


end

/-! ## The finite-cover isomorphism in positive degrees -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnpointedCover
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open DeligneClosedSupports (Algebraic)
open DeligneExceptional (pair projection pre enlarge pull_comp)
open DeligneMarked (Mark arrow)
open DeligneTerms (continuousMap)
open DeligneExcision (UniqueAway)
variable {X:Space} {M:Mark X} {ι:Type} {U:ι→Space}
    (f:∀i,U i⟶X)
abbrev op (M:Mark X) (k:ℕ) := LinearMap.pi fun i => RelativeBetti.pull k (projection (f i) M)
variable [Finite ι] [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [CompactSpace X.left]
    [∀i,LocallyOfFiniteType (U i).hom] [∀i,IsSeparated (U i).hom] [∀i,CompactSpace (U i).left]
    {f} (m:Algebraic M) (r:Ready f M)
include m r in
theorem bijective (k:ℕ) : Bijective (op f M (k+1)) := by
  let n:=k+1
  let a:=RelativeBetti.pull n (enlarge (larger r))
  let z:=DeligneClosedCover.split (ready m r) n
  let b:=fun i => RelativeBetti.pull n (enlarge (grow r i))
  have p (x:Cohomology (pair (bigger r)) n) (i:ι) : op f M n (a x) i=b i (z x i) := by
    rw [show z x i=RelativeBetti.pull n (projection (f i) (bigger r)) x from
      DeligneClosedCover.apply (ready m r) n x i]
    change RelativeBetti.pull n (projection (f i) M) (RelativeBetti.pull n (enlarge (larger r)) x)=
      RelativeBetti.pull n (enlarge (grow r i)) (RelativeBetti.pull n _ x)
    rw [←LinearMap.comp_apply,←LinearMap.comp_apply,←pull_comp,←pull_comp]
    exact congrArg (fun f => RelativeBetti.pull n f x) (DeligneExceptional.square (f i) (larger r)).symm
  have := DeligneModification.hausdorff X
  have v : Surjective a := DeligneFiniteExtras.surjective (larger r) m.closed (difference r) k
  constructor
  · intro x y h
    obtain ⟨u,rfl⟩:=v x
    obtain ⟨w,rfl⟩:=v y
    refine congrArg a (z.injective (funext fun i => (each r i k).1 ?_))
    exact (p u i).symm.trans ((congrFun h i).trans (p w i))
  intro y
  choose x h using fun i => (each r i k).2 (y i)
  obtain ⟨w,rfl⟩ := z.surjective x
  exact ⟨a w,funext fun i => (p w i).trans (h i)⟩

structure Claims : Prop where
  computes : ∀(X:Space) (ι:Type) [Finite ι] (U:ι→Space) [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [CompactSpace X.left] [∀i,LocallyOfFiniteType (U i).hom] [∀i,IsSeparated (U i).hom]
    [∀i,CompactSpace (U i).left] (f:∀i,U i⟶X) (M:Mark X),Algebraic M → Ready f M → ∀k,Bijective (op f M (k+1))
theorem verified : Claims := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => bijective⟩
end SharpPeriods.DeligneUnpointedCover
