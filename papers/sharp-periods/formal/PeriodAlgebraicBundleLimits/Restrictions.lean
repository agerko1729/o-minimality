module

public import PeriodAlgebraicBundleLimits.Tests

@[expose] public section

/-! # Testing every graded complement detects full product cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Cycles.Chains
variable {G : Diagram.Shape} {D D' : Diagram.System G} (F : Site D) (c : D.Cancel)
open Evaluation
theorem join (v : (F.total c).E) (h : ∀ k,∃ w,(F.total c).d w = (F.grade c).part k v) : ∃w,(F.total c).d w=v := by
  choose w hw using h
  let t : (F.total c).E := fun i n => w (n+G.level i+1) i n
  have ht (k) : (F.grade c).part k t = (F.grade c).part k (w (k+1)) := by
    funext i n;rw [Site.part,Site.part]
    by_cases e : n+G.level i=k
    · rw [ite_eq_left e,ite_eq_left e];unfold t;rw [e]
    · rw [ite_eq_right e,ite_eq_right e]
  have he (k) : (F.grade c).part k ((F.total c).d t)=(F.grade c).part k v := by
    cases k with
    | zero => rw [← hw,(F.grade c).zero,← (F.grade c).zero (w 0),hw,(F.grade c).idem]
    | succ k => rw [← (F.grade c).succ,ht,(F.grade c).succ,hw,(F.grade c).idem]
  refine ⟨t,funext fun i => funext fun n => ?_⟩
  have hv := congrArg (fun a : (F.total c).E => a i n) (he (n+G.level i))
  change (F.grade c).part _ _ i n = (F.grade c).part _ _ i n at hv
  rwa [Site.part,Site.part,ite_eq_left rfl,ite_eq_left rfl] at hv

theorem zero_of_tests (v : (complex D c).H) (h : ∀ k x,pairing c k v x=0) : v=0 := by
  obtain ⟨u,rfl⟩ := (complex D c).onto v
  apply ((complex D c).exact u).mpr
  exact join _ c u.val fun k => primitive c k u.val fun x => (Evaluation.formula c k u x).symm.trans (h _ _)

end SharpPeriods.AlgebraicBundleLimits


end

/-! ## Transport over a path with a continuous time coordinate -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
namespace Segment
variable {J : Type} [TopologicalSpace J] (p : J → Pt K) (r : Pt K → J)
    (hr : Continuous r) (he : LeftInverse r p)
abbrev source := S.bundle.pull p (S.joint p)
abbrev cochains := Inside.familyView (S := S) p (fun j => mem_range_self j)
def lift (i : G.Node) (n : ℕ) (σ : ↥(((Inside.full S (range p)).sets i).pick n)) :
    Simp ((source S p).X i) n := by
  refine ⟨fun t => ⟨(r (S.projection i (σ.val t)),σ.val t),?_⟩,?_⟩
  · obtain ⟨j,hj⟩ := σ.prop t
    change S.projection i (σ.val t)=p (r (S.projection i (σ.val t)))
    rw [← hj,he j]
  · exact ((hr.comp ((S.projection i).continuous.comp σ.val.continuous)).prodMk σ.val.continuous).subtype_mk _
def lower (i n) (σ : Simp ((source S p).X i) n) : ↥(((Inside.full S (range p)).sets i).pick n) :=
  ⟨((Inside.family S p).map i).comp σ,fun t => Inside.through p (fun j => mem_range_self j) i (σ t)⟩

theorem right (i n σ) : lower S p i n (lift S p r hr he i n σ) = σ := rfl
theorem left (i n σ) : lift S p r hr he i n (lower S p i n σ) = σ := by
  apply ContinuousMap.ext;intro t
  apply Subtype.ext
  apply Prod.ext
  · change r (S.projection i (σ t).val.2)=(σ t).val.1
    rw [(σ t).prop,he]
  · rfl
include hr he in
theorem faithful : Injective (cochains S p).h := by
  apply (Map.bijective (cochains S p) ?_).1
  let g : (Evaluation.complex _ (S.pull_cancel p)).E → (Inside.ordinary S (range p)).E :=
    fun v i n σ => v i n ⟨lift S p r hr he i n σ,fun _ => mem_univ _⟩
  have h : LeftInverse g (cochains S p).f := fun _ => rfl
  refine ⟨h.injective,fun v => ⟨g v,?_⟩⟩
  funext i n σ
  change v i n ⟨lift S p r hr he i n (lower S p i n σ.val),_⟩=v i n σ
  exact congrArg _ (Subtype.ext (left S p r hr he i n σ.val))

def Surjects (j : J) := ∀k,Surjective ((S.bundle.includeAt p (S.joint p) j rfl).betti k)
include hr he in
theorem detects (j : J) (hs : Surjects S p j) (v : (Inside.ordinary S (range p)).H)
    (hv : ∀k a, Inside.pair k (p j) (mem_range_self j) v a=0) : v=0 := by
  apply faithful S p r hr he
  rw [map_zero]
  apply zero_of_tests
  intro k b
  obtain ⟨a,rfl⟩ := hs k b
  exact (Inside.regard p (fun t => mem_range_self t) j rfl _ k v a).symm.trans (hv k a)
end Segment

end SharpPeriods.AlgebraicBundleLimits


end

/-! ## Restriction to parts of the base and naturality of tests -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
namespace Domain
abbrev total (O : Set (Pt K)) := Inside.active S E O
abbrev select (O : Set (Pt K)) := coords (Inside.tame S E O) S.square
abbrev topological (O : Set (Pt K)) := coords (Inside.full S O) S.square
abbrev test (O : Set (Pt K)) := (Inside.comparison S E O).total
theorem finite : (topological S O).finite (select S E O) (test S E O).f := by
  rintro ⟨i,n,σ⟩;exact finite_item (Inside.full S O) S.square i n ⟨σ.val,σ.prop.1⟩
theorem surj : Surjective (test S E O).f := by
  intro v
  let u : (Inside.ordinary S O).E := fun i n σ => ((Inside.tame S E O).sets i).value (v i) n σ.val
  refine ⟨u,?_⟩
  funext i n σ
  change ((Inside.tame S E O).sets i).value _ _ σ.val = _
  rw [Cochains.Kind.value,dite_eq_left σ.prop]
def compare (h : Inside.Captures S E O) := LinearEquiv.ofBijective (test S E O).h (Inside.captures S E O h)
def ordinary (j : W⊆O) : ((Inside.full S O).block S.square).Morphism ((Inside.full S W).block S.square) where
  map _ := Cochains.restrict (fun _ _ h x => j (h x))
  commutes _ _ _ _ := rfl
def restrict (j : W⊆O) : ((Inside.tame S E O).block S.square).Morphism ((Inside.tame S E W).block S.square) where
  map i := Cochains.cut (frame (E i)).map (preimage_mono j)
  commutes _ _ _ _ := rfl
abbrev cut (j : W⊆O) := (restrict S E j).total
theorem finite_cut (j : W⊆O) : (select S E O).finite (select S E W) (cut S E j).f := by
  rintro ⟨i,n,σ⟩;exact finite_item (Inside.tame S E O) S.square i n ⟨σ.val,fun z => j (σ.prop.1 z),σ.prop.2⟩
theorem square (j : W⊆O) : Map.Commutes (ordinary S j).total (cut S E j) (test S E O) (test S E W) :=
  fun _ => rfl
theorem pair (j : W⊆O) (hx : x∈W) (v : (Inside.ordinary S O).H) (k) :
    Inside.pair k x hx ((ordinary S j).total.h v) = Inside.pair k x (j hx) v := by
  obtain ⟨u,rfl⟩ := (Inside.ordinary S O).onto v
  simp only [Inside.pair,LinearMap.comp_apply];rfl

def at' (h : Inside.Captures S E O) (hx : x∈O) (k) (a : Cycle S k x) :=
  ((Inside.pair k x hx).flip a).comp (compare S E h).symm.toLinearMap
theorem eqn (h : Inside.Captures S E O) (hx : x∈O) (k) (a : Cycle S k x) (v : (Inside.ordinary S O).H) :
    at' S E h hx k a ((test S E O).h v) = Inside.pair k x hx v a := by
  change Inside.pair k x hx ((compare S E h).symm (compare S E h v)) a = _
  rw [LinearEquiv.symm_apply_apply]
theorem point (h : Inside.Captures S E O) (hx : x∈O) (k) (a : Cycle S k x) :
    Testable (select S E O) (at' S E h hx k a) := by
  let f := Inside.view (S := S) x hx
  have e : (at' S E h hx k a).comp (test S E O).h = ((Evaluation.pairing (S.fiber_cancel x) k).flip a).comp f.h :=
    LinearMap.ext (eqn S E h hx k a)
  refine descend (topological S O) _ (test S E O) (finite_d _ _) (finite S E)
    (lifts _ (surj S E) (Inside.captures S E O h).2) _ ?_
  rw [e]
  exact tests _ _ f (finite_pull _ _ _ _ _ _) (testable (S.fiber_cancel x) k a)
end Domain

end SharpPeriods.AlgebraicBundleLimits


end

/-! ## Variation of a fiber class as a finite functional of its differential -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
namespace Domain
def Captured := ∀ x,Inside.Captures S E {x}
variable (h : Captured S E)
abbrev endAt (hx : x∈O) := cut S E (singleton_subset_iff.mpr hx)
def single (k) (a : Cycle S k x) := (point S E (h x) (mem_singleton x) k a).choose
def read (hx : x∈O) (k) (a : Cycle S k x) := (single S E h k a).comp (endAt S E hx).f
theorem seen (k) (a : Cycle S k x) (v : (total S E {x}).Z) :
    single S E h k a v.val = at' S E (h x) (mem_singleton x) k a ((total S E {x}).cls v) :=
  (point S E (h x) (mem_singleton x) k a).choose_spec.2 v
theorem finite_read (hx : x∈O) (k) (a : Cycle S k x) : read S E h hx k a∈(select S E O).space :=
  (select S E O).pull _ (finite_cut S E _) _ (point S E (h x) (mem_singleton x) k a).choose_spec.1
theorem use_cut (hx : x∈W) (j : W⊆O) (k) (a : Cycle S k x) (v : (total S E O).E) :
    read S E h hx k a ((cut S E j).f v)=read S E h (j hx) k a v := rfl
theorem use_pair (hx : x∈O) (k) (a : Cycle S k x) (v : (total S E O).Z) (w : (Inside.ordinary S O).H)
    (hw : (test S E O).h w = (total S E O).cls v) :
    read S E h hx k a v.val=Inside.pair k x hx w a := by
  let j := singleton_subset_iff.mpr hx
  change single S E h k a ((cut S E j).z v).val = _
  rw [seen,← Map.cls,← hw,← (square S E j).classes,eqn,pair]

theorem variation (h' : Inside.Captures S E O) (hx : x∈O) (hy : y∈O) (k) (a : Cycle S k x) (b : Cycle S k y)
    (γ : Path x y) (hh : ∀ i,γ i∈O) (hc : Related S γ k a b) :
    ∃w∈(select S E O).space,∀ v,w ((total S E O).d v) = read S E h hy k b v - read S E h hx k a v := by
  let M := select S E O
  let d := (total S E O).d
  let A := read S E h hx k a
  let B := read S E h hy k b
  have he (v : (total S E O).E) (hv : d v=0) : (B-A) v=0 := by
    let u : (total S E O).Z := ⟨v,hv⟩
    obtain ⟨w,hw⟩ := (Inside.captures S E O h').2 ((total S E O).cls u)
    have hg := Inside.travels γ hh hx hy k w a b hc
    rw [← use_pair S E h hx k a u w hw,← use_pair S E h hy k b u w hw] at hg
    exact sub_eq_zero.mpr hg.symm
  obtain ⟨u,hu,e⟩ := M.factor M (M.space.sub_mem (finite_read S E h hy k b) (finite_read S E h hx k a))
    (finite_d _ _) he
  exact ⟨u,hu,LinearMap.congr_fun e⟩
include h in
theorem exact {J : Type} [TopologicalSpace J] (p : J → Pt K) (r : Pt K → J)
    (hr : Continuous r) (he : LeftInverse r p) (j : J) (hs : Segment.Surjects S p j)
    (hc : Inside.Captures S E (range p)) (v : (total S E (range p)).Z)
    (hv : (endAt S E (mem_range_self j)).f v.val = 0) : ∃ u,(total S E (range p)).d u=v.val := by
  obtain ⟨w,hw⟩ := (Inside.captures S E _ hc).2 ((total S E (range p)).cls v)
  have hz : w=0 := by
    apply Segment.detects S p r hr he j hs w
    intro k a
    rw [← use_pair S E h _ k a v w hw,read,LinearMap.comp_apply,hv,map_zero]
  exact ((total S E _).exact v).mp (hw.symm.trans (by rw [hz,map_zero]))
end Domain

end SharpPeriods.AlgebraicBundleLimits
