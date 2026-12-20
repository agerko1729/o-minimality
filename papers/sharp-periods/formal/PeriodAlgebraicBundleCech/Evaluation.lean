module

public import PeriodAlgebraicBundleCech.Display

@[expose] public section

/-! # Ordinary cocycles realizing the relative integration comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleLine AlgebraicBundleLimits AlgebraicBundleTransport
open AlgebraicBundleSheet AlgebraicBundlePeriod Cycles.Chains
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) (x : Pt K)
open AlgebraicBundleTruncation.Diagram (reduction send)
namespace Compare
abbrev view := Inside.view (S := S) x (mem_singleton x)
def Computes (w : (Inside.ordinary S {x}).Z) (v : S.absolute.E) :=
  (Domain.test S E {x}).f w.val = (send S E {x}).f v

theorem represents (v : S.rel.Z) (a : S.absolute.E) (h : (reduction S).f a=v.val) :
    ∃w : (Inside.ordinary S {x}).Z,(Inside.ordinary S {x}).cls w = homology S E x (S.rel.cls v) ∧
    Computes S E x w a := by
  let r := Domain.test S E {x}
  have hr := Inside.captures S E {x} (captured S E x)
  obtain ⟨w,hw⟩ := AlgebraicBundleLimits.lifts r (Domain.surj S E) hr.2 ((integration S E x).z v)
  refine ⟨w,hr.1 ?_,?_⟩
  · change r.h _ = r.h _
    rw [Map.cls,hw,← Map.cls]
    exact (characterized S E x _).symm
  change r.f w.val = _
  rw [← agrees S E x a,h]
  exact congrArg Subtype.val hw

abbrev into (i : G.Node) := (Inside.fiber S x).map i
variable {i : G.Node} {n : ℕ} (σ : Simp ((S.bundle.fiber x).X i) n)
abbrev Tame := (into S x i).comp σ ∈ tame (frame (E i)).map n
def used (h : Tame S E x σ) :
    AlgebraicBundleCompare.simplex (E i) (Inside.locus S {x} i) n :=
  ⟨(into S x i).comp σ,fun u => (σ u).prop,h⟩

omit [Algebra.FiniteType ℂ K] in
theorem sample (hs : Tame S E x σ)
    {w : (Inside.ordinary S {x}).Z} {a : S.absolute.E} (h : Computes S E x w a) :
    Evaluation.cochain (S.fiber_cancel x) ((view S x).f w.val) n i (atom σ) =
      AlgebraicBundleCompare.read (E i) (Inside.locus S {x} i) n (a i n) (used S E x σ hs) := by
  rw [Evaluation.simple]
  have e := congrFun h i
  rw [AlgebraicBundleTruncation.Diagram.entry] at e
  exact congrFun (congrFun e n) (used S E x σ hs)

theorem value {w : (Inside.ordinary S {x}).Z} {v : S.rel.Z}
    (hv : (Inside.ordinary S {x}).cls w = homology S E x (S.rel.cls v))
    (k : ℕ) (t : (S.bundle.fiber x).cycles k) :
    functional S E x k (S.rel.cls v) ((S.bundle.fiber x).classOf k t) =
      (Evaluation.cochain (S.fiber_cancel x) ((view S x).f w.val)).total k t.val := by
  unfold AlgebraicBundlePeriod.functional
  rw [LinearMap.comp_apply,← hv,Inside.pair,LinearMap.comp_apply,Map.cls]
  rfl
end Compare
end SharpPeriods.AlgebraicBundleCech


end

/-! ## Sampling the same polynomial representatives on the two diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable (ha : Plain A) {k : ℕ}
open Cech
open Hartshorne Cycles.Chains AlgebraicBundleStokes AlgebraicBundleTransport MeasureTheory
variable (E : AffineRings.Layout A.cochains) (s : Pt K) {n : ℕ} {i : Index m}
namespace Form

omit [Algebra ℂ K] in
theorem agree {R : Type} [CommRing R] [Algebra K R] [Algebra ℂ R] (P : Sample K R ℂ n) (Q : Sample ℂ R ℂ n)
    (hp : P.point=Q.point) (ht : P.tangent=Q.tangent) (w : Raw R n) :
    P.read (project K R n w)=Q.read (project ℂ R n w) := by
  simp only [project_sum,map_sum,Sample.read_scale,Sample.read_symbol,hp,Sample.det,ht]

abbrev chart := E.realize A.constant
abbrev ambient (w : ∀n i, Raw (A.ring i) n) := ((chart A E).forms w).ambient
abbrev area (i : Index m) := Inside.locus (rings A) {s} i
abbrev slot := Display.slot A E s
variable (σ : Simp (((rings A).bundle.fiber s).X i) n)
abbrev image := ((Display.fiber A ha E s).map i).comp σ
abbrev movable := image A ha E s σ ∈ tame (E.coords.place (slot A E s) i) n
theorem eligible (h : movable A ha E s σ) : Compare.Tame (rings A) (presentation A E) s σ := h
abbrev simplex (h : movable A ha E s σ) :=
  Compare.used (rings A) (presentation A E) s σ (eligible A ha E s σ h)

variable (w : ∀n i,Raw (A.ring i) n) (v : A.cochains.Cochain) (hw : A.cochains.Represents v w)
include hw in
theorem same (h : movable A ha E s σ) :
    (ambient A E w).cochain (slot A E s) n i (atom (image A ha E s σ)) =
    AlgebraicBundleCompare.read (E.space i) (area A s i) n (absolute A w i n) (simplex A ha E s σ h) := by
  let L := chart A E
  let t := slot A E s
  let p := image A ha E s σ
  let F := E.coords.place t i
  let u := (ambient A E w).field t n i
  let T := E.space i
  let B := area A s i
  let r := simplex A ha E s σ h
  change Cycles.Chains.extend (fun ρ : Simp ((E.bundle.fiber t).X i) n => Cycles.Chains.integrate (F.comp ρ) u) (atom p) = _
  rw [extend_atom]
  obtain ⟨_,hs⟩ := show p ∈ tame F n from h
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Cycles.analytic_ae hs),
    ae_restrict_mem (Cycles.compact_simplex n).isClosed.measurableSet] with z hz he
  let a := Diagram.Charted.test E.coords t (sample p) z (hz he)
  let b : Intrinsic.Test ((AlgebraicBundleSheet.frame T).map '' B) n :=
    ⟨sample ((AlgebraicBundleSheet.frame T).map.comp r.val),z,hz he,
      Eventually.of_forall fun y => ⟨_,r.prop.1 (asDelta y),rfl⟩⟩
  let P := L.sample (mem_univ t) a (Cycles.frame n)
  let Q := (readAlg T B).sample b (Cycles.frame n)
  have eq (c) : Hartshorne.slice (E.value i) t c ∘ a.map = T.value c ∘ b.map :=
    funext fun _ => E.value_at i c t _
  have hp : P.point=Q.point := by
    apply RingHom.ext
    intro c
    exact ((L.reads _ (mem_univ t) i).point_apply a _ c).trans
      ((congrFun (eq c) z).trans ((readAlg T B).point_apply b _ c).symm)
  have ht : P.tangent=Q.tangent := by
    funext c j
    exact congrArg (fun f => fderiv ℝ f z (Cycles.frame n j)) (eq c)
  refine (L.read_density (mem_univ t) hw (sample p) z (hz he)).trans ?_
  exact (P.compute _ (by decide) (hw n i)).trans
    ((agree P Q hp ht (w n i)).trans ((Integral.good _ _).value b).symm)
end Form
end SharpPeriods.AlgebraicBundleCech


end

/-! ## Equality of integration functionals on tame representatives -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
open Cycles.Chains AlgebraicBundleBase
namespace Lift
variable {G : Diagram.Shape} {D F : Diagram.System G}
    (f : D.Morphism F) (hf : Invertible f) (k : ℕ)
abbrev inv (i) := (hf i).choose
def back (v : F.Total) : D.Total := fun n i => mapping (inv f hf i) n (v n i)
theorem recover (v : F.Total) : f.lift (back f hf v)=v := by
  funext n i
  change mapping (f.map i) n (mapping (inv f hf i) n (v n i))=_
  rw [← mapping_comp,show (f.map i).comp (inv f hf i)=ContinuousMap.id _ from
    ContinuousMap.ext (hf i).choose_spec.2,mapping_id]
def cycle (v : F.cycles k) : D.cycles k :=
  ⟨back f hf v.val,f.cycle_of (fun i => (hf i).choose_spec.1.injective) ((recover f hf v.val).symm ▸ v.prop)⟩
theorem inverse (v : F.cycles k) :
    (LinearEquiv.ofBijective (f.betti k) (hf.betti k)).symm (F.classOf k v) = D.classOf k (cycle f hf k v) := by
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact congrArg (F.classOf k) (Subtype.ext (recover f hf v.val).symm)
theorem total (v : F.cycles k) (p : D.Cochain) (q : F.Cochain)
    (h : ∀ n i σ,σ ∈ (v.val n i).support → p n i (atom ((inv f hf i).comp σ))= q n i (atom σ)) :
    p.total k (cycle f hf k v).val = q.total k v.val := by
  change (∑n∈Finset.range (k+1),∑i,p n i (back f hf v.val n i)) = ∑n∈Finset.range (k+1),∑i,q n i (v.val n i)
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  change p n i (mapping (inv f hf i) n (v.val n i)) = q n i (v.val n i)
  rw [← sum_atoms (v.val n i),map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun σ hs => ?_
  rw [map_smul,map_smul,map_smul,mapping_atom,h n i σ hs]
end Lift
end SharpPeriods.AlgebraicBundleCech


end

/-! ## The graded pairing is the Čech pairing -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable (ha : Plain A) {k : ℕ}
open Cech
open Hartshorne Cycles.Chains AlgebraicBundleStokes AlgebraicBundleTransport MeasureTheory
variable (E : AffineRings.Layout A.cochains) (s : Pt K) {n : ℕ} {i : Index m}
namespace Form
variable [Algebra.FiniteType ℂ K] [Nontrivial K] (u : A.cochains.Cohomology k)
open AlgebraicBundlePeriod
abbrev retained (b : (E.bundle.fiber (slot A E s)).H k) :=
  period (rings A) (presentation A E) s k (relative A ha u)
    ((Display.linear A ha E s k).symm ((E.bundle.fiber (slot A E s)).identify k b))

theorem evaluates :
    Hartshorne.Evaluates (E.geometry A.constant A.cancel k) (chart A E) u (slot A E s)
      (retained A ha E s u) := by
  intro v hv w hw b hb
  subst u
  let S := rings A
  let F := presentation A E
  let t := slot A E s
  let G := Display.fiber A ha E s
  let hg := Display.invertible A ha E s
  let c := Lift.cycle G hg k b
  unfold retained
  rw [class_eq,Diagram.System.identify_project]
  change AlgebraicBundlePeriod.functional S F s k (S.rel.cls (cocycle A ha v))
    ((LinearEquiv.ofBijective (G.betti k) (hg.betti k)).symm ((E.bundle.fiber t).classOf k b)) = _
  rw [Lift.inverse G hg k]
  obtain ⟨z,hz,he⟩ := Compare.represents S F s (cocycle A ha v) (absolute A w) (lifts_absolute A ha v hw)
  rw [Compare.value S F s hz]
  apply Lift.total
  intro j l σ hs
  let ρ := (Lift.inv G hg l).comp σ
  have e : image A ha E s ρ = σ := ContinuousMap.ext fun y => (hg l).choose_spec.2 (σ y)
  have h : movable A ha E s ρ := by
    unfold movable
    rw [e]
    exact hb j l hs
  have hh := same A ha E s ρ w v.val hw h
  rw [e] at hh
  exact (Compare.sample S F s ρ (eligible A ha E s ρ h) he).trans hh.symm

theorem comparison : retained A ha E s u = (E.pairing A.constant A.cancel u).value (slot A E s) :=
  (E.unique _ _ _ _).unique (evaluates A ha E s u) (E.evaluates _ _ _ _)
end Form
end SharpPeriods.AlgebraicBundleCech
