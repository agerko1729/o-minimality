module

public import PeriodAlgebraicBundleTruncation

@[expose] public section

/-! # Tame comparison on each affine fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePeriod

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
open Stokes.Description
theorem captured [Algebra.FiniteType ℂ K] : Domain.Captured S E := by
  let B := AffineRings.affine K
  intro x i
  let F := E i
  have h : (frame F).map '' Inside.locus S {x} i =
      {z | z ∈ (frame F).map '' univ ∧ ∀j,F.value (algebraMap K (S.R i) (B.gen j)) z = x (B.gen j)} := by
    ext z;constructor
    · rintro ⟨y,h,rfl⟩
      change S.projection i y=x at h
      exact ⟨⟨y,mem_univ _,rfl⟩,fun j => (F.value_store _ y).trans (DFunLike.congr_fun h _)⟩
    rintro ⟨⟨y,_,rfl⟩,h⟩
    refine ⟨y,B.injective ?_,rfl⟩
    unfold AffineRings.Affine.store
    exact congrArg _ (funext fun j => (F.value_store _ y).symm.trans (h j))
  refine Cochains.Describes.captures ?_
  change Described (fun z => z∈(frame F).map '' Inside.locus S {x} i)
  rw [h]
  exact (AlgebraicBundleSheet.full F).both (Described.all fun j =>
    (F.polynomial (algebraMap K (S.R i) (B.gen j))).eqv (AffineRings.CPoly.const _))

end SharpPeriods.AlgebraicBundlePeriod


end

/-! ## Descending the integral through the relative Kähler complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePeriod

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
namespace Factor
open AlgebraicBundleTruncation
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
    {n : ℕ} (T : DeRham.Sample ℂ R ℂ n) (h : ∀ a : K,T.tangent (algebraMap K R a)=0)
def change : DeRham.Sample K R ℂ n := ⟨T.point,T.tangent,h,T.add,T.mul⟩
theorem read (v : DeRham.Omega ℂ R n) : (change T h).read (forget K R n v) = T.read v := by
  obtain ⟨a,rfl⟩ := DeRham.symbol_surj ℂ v
  rw [forget_sum]
  simp only [DeRham.project_sum,map_sum,DeRham.Sample.read_scale,DeRham.Sample.read_symbol]
  rfl
theorem null (x : Pt K) {v : S.absolute.E} (hv : (reduction S).f v=0) : (send S E {x}).f v=0 := by
  funext i
  rw [AlgebraicBundleTruncation.Diagram.entry]
  have he : (π K (S.R i)).f (v i)=0 := (AlgebraicBundleTruncation.Diagram.node S v i).symm.trans (congrFun hv i)
  apply Extension.null
  intro n z
  let T := Kernel.sample (E i) z
  have hb (a : K) : T.tangent (algebraMap K (S.R i) a)=0 :=
    Kernel.constant _ z _ (x a) (fun y hy => DFunLike.congr_fun (show S.projection i y=x from hy) a)
  have e := read T hb (v i n)
  rw [show forget K _ _ _=0 from congrFun he n,map_zero] at e
  exact e.symm
end Factor

theorem splits {C D : System} (p : Map C D) (h : Surjective p.f) :
    ∃ u : D.E →ₗ[ℂ] C.E,∀ v,p.f (u v)=v := by
  obtain ⟨u,hu⟩ := p.f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  exact ⟨u,LinearMap.congr_fun hu⟩
def pick : S.rel.E →ₗ[ℂ] S.absolute.E := (splits _ (AlgebraicBundleTruncation.Diagram.onto S)).choose
theorem projects (u : S.rel.E) : (reduction S).f (pick S u)=u :=
  (splits _ (AlgebraicBundleTruncation.Diagram.onto S)).choose_spec _
def integrate (x : Pt K) := (send S E {x}).f.comp (pick S)
theorem agrees (x : Pt K) (v : S.absolute.E) : integrate S E x ((reduction S).f v)=(send S E {x}).f v := by
  have e := Factor.null S E x (v := pick S ((reduction S).f v)-v) (by rw [map_sub (reduction S).f,projects];exact sub_self ((reduction S).f v))
  rwa [map_sub (send S E _).f,sub_eq_zero] at e
def integration (x : Pt K) : Map S.rel (Domain.total S E {x}) where
  f := integrate S E x
  chain v := by
    obtain ⟨u,rfl⟩ := AlgebraicBundleTruncation.Diagram.onto S v
    rw [Map.chain,agrees,agrees,Map.chain]

end SharpPeriods.AlgebraicBundlePeriod


end

/-! ## The fiberwise singular functional of a relative cohomology class -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePeriod

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
variable [Algebra.FiniteType ℂ K] (x : Pt K)
def homology := (Domain.compare S E (captured S E x)).symm.toLinearMap.comp (integration S E x).h
def functional (k : ℕ) := (Inside.pair (S := S) k x (mem_singleton x)).comp (homology S E x)
def period (k : ℕ) := (functional S E x k).comp (S.grade.H k).subtype
theorem characterized (v) : (Domain.test S E {x}).h (homology S E x v) = (integration S E x).h v :=
  LinearEquiv.apply_symm_apply (Domain.compare S E (captured S E x)) _
theorem read (v : S.rel.Z) (k : ℕ) (a : Cycle S k x) :
    functional S E x k (S.rel.cls v) a =
      AlgebraicBundleTruncation.value S E (pick S v.val) (captured S E) k x a := by
  have h := Domain.seen S E (captured S E) k a ((integration S E x).z v)
  rw [← Map.cls] at h
  exact h.symm

variable {m} {D : Coframe.Coordinates ℂ K (Fin m)} (P : Clock D) (ho : Encoded S E P.p)
    (hs : Segment.Surjects S P.p 0) {k : ℕ} (b : Section S k) (hb : Parallel S P.area k b)
include ho hs hb in
theorem continuity (v : S.H k) :
    ContinuousAt (fun i => period S E (P.p i) k v (b (P.p i))) 0 := by
  obtain ⟨u,hu⟩ := S.rel.onto v.val
  have hc : AlgebraicBundleTruncation.Diagram.Relative S (pick S u.val) := by
    rw [AlgebraicBundleTruncation.Diagram.Relative,projects];exact u.prop
  have h := AlgebraicBundleTruncation.limit S E P _ hc (captured S E) ho hs b hb
  have e (x : Pt K) : period S E x k v (b x) =
      AlgebraicBundleTruncation.value S E (pick S u.val) (captured S E) k x (b x) := by
    change functional S E x k v.val _ = _
    rw [← hu,read]
  exact h.congr (Eventually.of_forall (fun i => (e (P.p i)).symm))

end SharpPeriods.AlgebraicBundlePeriod
