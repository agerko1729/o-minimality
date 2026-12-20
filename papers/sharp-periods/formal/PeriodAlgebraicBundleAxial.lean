module

public import PeriodAlgebraicBundleClasses

@[expose] public section

/-! # Detecting individual degrees on paths -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAxial
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport AlgebraicBundleLimits AlgebraicBundleTruncation
open Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : SharpPeriods.Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
abbrev Bound (p : Time → Pt K) (k : ℕ) := Surjective ((S.bundle.includeAt p (S.joint p) 0 rfl).betti k)
def Paths (k : ℕ) := ∀ p : C(Time,Pt K),Bound S p (k+1)
theorem paths (h : AlgebraicBundleApproach.Surjects S) (k : ℕ) : Paths S k := fun p => h p (k+1)
abbrev tame (O : Set (Pt K)) := (Inside.tame S E O).grade S.square
abbrev all (O : Set (Pt K)) := (Inside.full S O).grade S.square
theorem preserve : (all S O).Preserves (tame S E O) (Domain.test S E O) := by
  intro k v;funext i n
  rw [Site.part]
  change _ = fun σ => (all S O).part k v i n _
  rw [Site.part];split <;> rfl
theorem cut (h : W⊆O) : (tame S E O).Preserves (tame S E W) (Domain.cut S E h) := by
  intro k v;funext i n
  rw [Site.part]
  change _ = fun σ => (tame S E O).part k v i n _
  rw [Site.part];split <;> rfl
variable (p : Time → Pt K)
theorem segment : (all S (range p)).Preserves (Evaluation.P _ (S.pull_cancel p)) (Segment.cochains S p) := by
  intro k v;funext i n
  rw [Site.part]
  change _ = fun σ => (all S (range p)).part k v i n _
  rw [Site.part];split <;> rfl
variable (r : C(Pt K,Time)) (he : LeftInverse r p) (k : ℕ) (hs : Bound S p k)
include he hs in
theorem detects (v : (Inside.ordinary S (range p)).H)
    (hv : ∀a, Inside.pair k (p 0) (mem_range_self 0) v a=0) : (all S (range p)).mark k v=0 := by
  apply Segment.faithful S p r r.continuous he
  rw [map_zero,← (segment S p).commutes]
  let c := S.pull_cancel p
  let A := Evaluation.complex _ c
  obtain ⟨u,hu⟩ := A.onto ((Segment.cochains S p).h v)
  rw [← hu,Grade.cls]
  apply (A.exact _).mpr
  apply Evaluation.primitive
  intro x
  change Evaluation.value c k u.val x.val=0
  rw [← Evaluation.formula c k u,hu]
  obtain ⟨a,ha⟩ := hs ((Segment.source S p).classOf k x)
  rw [← ha]
  exact (Inside.regard p (fun t => mem_range_self t) 0 rfl _ k v a).symm.trans (hv a)
include he hs in
theorem primitive (h : Domain.Captured S E) (hc : Inside.Captures S E (range p))
    (v : (Domain.total S E (range p)).Z) (hv : (Domain.endAt S E (mem_range_self (0:Time))).f v.val=0) :
    ∃u,(Domain.total S E (range p)).d u=(tame S E (range p)).part k v.val := by
  obtain ⟨w,hw⟩ := (Inside.captures S E _ hc).2 ((Domain.total S E (range p)).cls v)
  have hz := detects S p r he k hs w (fun a => by
    rw [← Domain.use_pair S E h _ k a v w hw,Domain.read,LinearMap.comp_apply,hv,map_zero])
  apply ((Domain.total S E _).exact ((tame S E _).z k v)).mp
  rw [← Grade.cls,← hw,(preserve S E).commutes,hz,map_zero]
end SharpPeriods.AlgebraicBundleAxial


end

/-! ## Continuity only needs specialization in the next homological degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAxial
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport AlgebraicBundleLimits AlgebraicBundleTruncation
open Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : SharpPeriods.Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open Domain
variable {p : C(Time,Pt K)} (h : Captured S E) (ho : Encoded S E p)
    (r : C(Pt K,Time)) (he : LeftInverse r p) {k : ℕ} (hs : Bound S p (k+1))
    (b : Section S k) (hb : Parallel S (range p) k b)
    (v : (total S E (range p)).E) (t : Truncations S E v)
abbrev part := (tame S E (range p)).part
include t in
theorem tends (l) : (select S E (range p)).Limit (𝓝 (0:Time))
    (fun a => part S E l (t.value a).val) 0 := by
  rintro ⟨i,n,σ⟩
  change Tendsto (fun a => (tame S E (range p)).part l (t.value a).val i n σ) _ (𝓝 0)
  change Tendsto (fun a => (if n+G.level i=l then (t.value a).val i n else 0) σ) _ _
  split
  · exact t.converges ⟨i,n,σ⟩
  · exact tendsto_const_nhds
include ho he hs hb t in
theorem continuous : ContinuousAt (result S E h b (part S E k v)) 0 := by
  let γ : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  let e : ∀ i,γ i∈range p := fun i => mem_range_self i
  obtain ⟨w,hw,e⟩ := variation S E h ho.1 (mem_range_self 0) (mem_range_self 1) k _ _ γ e (hb _ _ γ e)
  let y := part S E k v
  let z := fun a => part S E (k+1) (t.value a).val
  have eq (a : Time) : result S E h b y a = w (z a) + result S E h b y 0 := by
    obtain ⟨u,hu⟩ := primitive S E p r he _ hs h ho.1 (t.value a) (t.end' a)
    have hb' := step S E h b hb (split p a) (ho.2 a).1 (ho.2 a).2 y u
      (by rw [hu,← cut S E, t.low,cut S E,← Grade.succ])
      (by rw [hu,← cut S E,t.high,map_zero])
    change (total S E _).d u=z a at hu
    rw [← hu,e];exact sub_eq_iff_eq_add.mp hb'
  have hv := ((select S E _).converge (tends S E v t (k+1)) hw).add_const (result S E h b y 0)
  change Tendsto (fun a => w (z a)+_) _ _ at hv
  rw [map_zero,zero_add,← funext eq] at hv
  exact hv
end SharpPeriods.AlgebraicBundleAxial


end

/-! ## Axial limits of individual graded relative periods -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAxial
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport AlgebraicBundleLimits AlgebraicBundleTruncation
open Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : SharpPeriods.Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundlePeriod AlgebraicBundleTruncation.Diagram
theorem reduces : S.abs.grade.Preserves S.grade (reduction S) := by
  intro k v;funext i n
  rw [Rings.part,node,node]
  change _=AlgebraicBundleRelative.forget K (S.R i) n (S.abs.grade.part k v i n)
  rw [Rings.part];split
  · rfl
  · exact (map_zero _).symm
theorem sends : S.abs.grade.Preserves (tame S E O) (send S E O) := by
  intro k v;funext i n
  rw [Site.part,entry,entry]
  funext σ
  change _=AlgebraicBundleCompare.read (E i) (Inside.locus S O i) n (S.abs.grade.part k v i n) σ
  rw [Rings.part];split
  · rfl
  · exact (congrFun (congrFun (map_zero ((M S E O i).send.f)) n) σ).symm
variable [Algebra.FiniteType ℂ K] {m} {D : Coframe.Coordinates ℂ K (Fin m)} (P : Clock D)
    (ho : Encoded S E P.p) {k : ℕ} (hs : Bound S P.p (k+1)) (b : Section S k) (hb : Parallel S P.area k b)
include ho hs hb in
theorem continuity (w : S.H k) :
    ContinuousAt (fun i => period S E (P.p i) k w (b (P.p i))) 0 := by
  obtain ⟨u,hu⟩ := S.rel.onto w.val
  let v := pick S u.val
  let c := S.grade.z k u
  let z := S.abs.grade.part k v
  have hz : (reduction S).f z = c.val := by
    unfold z;rw [← reduces S,show (reduction S).f v=u.val from projects S _];rfl
  have hc : S.rel.cls c=w.val := by rw [← Grade.cls,hu];exact (Grade.mem _ _ _).mp w.prop
  have hv : Relative S v := by unfold Relative v; rw [projects];exact u.prop
  have h := continuous S E (captured S E) ho P.r P.retract hs b hb _ (truncate S E P v hv)
  have eq (i : Time) : Domain.result S E (captured S E) b (part S E k ((send S E P.area).f v)) i=
      period S E (P.p i) k w (b (P.p i)) := by
    let x := P.p i
    let j : {x}⊆P.area := singleton_subset_iff.mpr (mem_range_self _)
    have e : (Domain.cut S E j).f ((tame S E P.area).part k ((send S E P.area).f v))=integrate S E x c.val := by
      rw [sends S E,restriction S E,← hz,AlgebraicBundlePeriod.agrees]
    refine (congrArg (Domain.single S E (captured S E) k (b x)) e).trans ?_
    change value S E (pick S c.val) _ k x (b x)=functional S E x k w.val (b x)
    rw [← hc,AlgebraicBundlePeriod.read]
  exact h.congr (Eventually.of_forall eq)
end SharpPeriods.AlgebraicBundleAxial


end

/-! ## Extension from the tested homological degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAxial
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport AlgebraicBundleLimits AlgebraicBundleTruncation
open Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : SharpPeriods.Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleApproach AlgebraicBundlePeriod AlgebraicBundleExtension
variable [Algebra.Smooth ℂ K] {k r m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)}
    (u : Rows S k r) (v : S.H k)
theorem approached (hb : Behaves S u) (hs : Paths S k) (i : Fin r) :
    AlgebraicBundleExtension.Approach D.x (fun x => coefficients S E u v x i) := by
  apply approach S E
  intro x
  choose O hO b bx bp bc using fun j : Fin r => hb x ((u x).symm (Pi.single j 1))
  refine ⟨⋂j,O j,iInter_mem.mpr hO,fun P hz hp hc => ?_⟩
  let A : Pt K → Matrix (Fin r) (Fin r) ℂ := fun y j => u y (b j y)
  have e : A x=1 := by
    ext j l
    change u x (b j x) l = _
    rw [bx,LinearEquiv.apply_symm_apply,Pi.single_apply,Matrix.one_apply]
    simp only [eq_comm (a := l)]
  let f : Time → Fin r → ℂ := fun y j => period S E (P.p y) k v (b j (P.p y))
  have hf (j) : ContinuousAt (fun y => f y j) 0 :=
    AlgebraicBundleAxial.continuity S E P hc (hs _) (b j)
      (fun _ _ γ hγ => bp j _ _ γ (fun t => mem_iInter.mp (hp (hγ t)) j)) v
  have he (y : Time) : (A (P.p y)).mulVec (coefficients S E u v (P.p y)) = f y :=
    funext fun j => pairing S E u v _ _
  have ha (j l) : ContinuousAt (fun t => A (P.p t) j l) 0 :=
    (continuousAt_pi.mp (bc j) l).comp_of_eq P.p.continuous.continuousAt hz
  exact Solve.solve (M := fun y => A (P.p y)) ha (by rw [hz,e,Matrix.det_one];exact one_ne_zero)
    (u := fun y => coefficients S E u v (P.p y)) hf he i

theorem extend (D : Coframe.Coordinates ℂ K (Fin m)) (hb : Behaves S u) (hs : Paths S k)
    (hg : ∀ i,DenseRegular (fun x => coefficients S E u v x i)) : ∃!a,Represents S E u v a := by
  choose a ha hu using fun i =>
    AlgebraicBundleExtension.extend (AffineArithmetic.coordinates D) (hg i) (approached S E u v hb hs i)
  exact ⟨a,(criterion S E u v a).mpr (fun x i => ha i x),
    fun b he => funext fun i => hu i _ (fun x => (criterion S E u v b).mp he x i)⟩


def Claims : Prop :=
  ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {G : SharpPeriods.Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) {k r n : ℕ} (u : Rows S k r) (v : S.H k)
    (_ : Coframe.Coordinates ℂ K (Fin n)),Behaves S u → Paths S k →
    (∀ i,DenseRegular (fun x => coefficients S E u v x i)) → ∃! a,Represents S E u v a
theorem verified : Claims := fun S E _ _ _ u v D h b c => extend S E u v D h b c
end SharpPeriods.AlgebraicBundleAxial
