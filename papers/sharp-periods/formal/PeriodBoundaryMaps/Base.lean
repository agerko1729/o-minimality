module

public import PeriodBoundaryMaps.Frames

@[expose] public section

/-!
# Joint descent from a family covering a Zariski dense open
-/

namespace SharpPeriods.BoundaryMaps

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Meromorphic representatives are functorial for algebraic maps
-/

section d29near

open scoped Classical AlgebraicGeometry Schemes
open BoundaryInvariance
open Hodge (CoverFrame upper Vec)
open MixedInverseImage (base)
open HodgeWeights (Flag)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
  {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
open RelativeBetti.DiscMonodromy
open RelativeBetti.Monodromy (punctured)
open AlgebraicBundle (Op FieldPoint)
open CurveTest.DiscGerm (K)
open scoped CurveTest CurveTest.DiscGerm

theorem corresponds (U:Op X)(G:Germ (Op.ring U))(V:Op Y)(H:Germ (Op.ring V))
    (he:FieldPoint.ofMap U G.germ ≫ i=FieldPoint.ofMap V H.germ) :
    (fun z=>Schemes.along i (Op.point U (G.point z)))=ᶠ[𝓝[≠] 0](fun z=>Op.point V (H.point z)) := by
  let p:=FieldPoint.ofMap U G.germ
  have hv : p.center∈i.left ⁻¹ᵁ V.val := by
    change FieldPoint.center (p ≫ i)∈V.val
    rw [show p ≫ i=FieldPoint.ofMap V H.germ from he]
    exact FieldPoint.from_mem _ _
  obtain ⟨B,hb,hB⟩ := Op.neighborhood _ _ hv
  let _ : Algebra.FiniteType ℂ (Op.ring B) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart B).ring)
  let _ : Algebra.FiniteType ℂ (Op.ring V) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart V).ring)
  obtain ⟨A,ha⟩ := models (p.onRing B hb)
  obtain ⟨f,hf⟩ := square i V B hB
  have hp : FieldPoint.ofMap B A.germ=p := by rw [ha];exact Over.OverMorphism.ext (p.factors B hb)
  have ht : A.germ.comp f=H.germ := by
    apply Schemes.spec_inj
    apply (cancel_mono (enter V)).mp
    rw [Schemes.spec_comp,Category.assoc,hf,← Category.assoc]
    exact (congrArg (· ≫ i) hp).trans he
  have eqn : H.point=ᶠ[𝓝[≠] 0](fun z=>(A.point z).comp f) :=
    RelativeBetti.Monodromy.joint fun x=>(H.germ_rep x).eq (A.germ_rep _) (DFunLike.congr_fun ht x).symm
  filter_upwards [BoundaryOverlap.agreement U B G A hp.symm,eqn] with z hz hr
  rw [hz,hr]
  change (Schemes.specMap _ ≫ enter B) ≫ i=Schemes.specMap _ ≫ enter V
  rw [Schemes.spec_comp,Category.assoc,Category.assoc,hf]

variable {d s:ℤ}(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
theorem chart (a:FieldPoint Y K) :
    ∃(J:AlgebraicBundle.Chart D.image.M)(G:Germ J.ring),FieldPoint.ofMap J.U G.germ=a := by
  obtain ⟨J,hJ,_⟩ := GeometricAffine.integral_chart D.image.M a.center
  obtain ⟨G,hg⟩ := models (a.onRing J.U hJ)
  exact ⟨J,G,by rw [hg];exact Over.OverMorphism.ext (a.factors _ _)⟩

include D in
theorem mapped {c:ℝ}{f:C(punctured c,Schemes.Point X)}(h:Meromorphic f) :
    Meromorphic ((points i).comp f) := by
  obtain ⟨U,G,hg⟩ := h
  obtain ⟨J,A,ha⟩:=chart D (FieldPoint.ofMap U G.germ ≫ i)
  refine ⟨J.U,A,?_⟩
  filter_upwards [hg,corresponds U G J.U A ha.symm] with z hz hh hw
  exact (congrArg (Schemes.along i) (hz hw)).trans hh

end d29near

/-!
## Pullback along maps of base schemes preserving the two flags
-/

section d29map

open scoped Classical AlgebraicGeometry Schemes
open BoundaryInvariance
open Hodge (CoverFrame upper Vec)
open MixedInverseImage (base)
open HodgeWeights (Flag)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
  {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
open RelativeBetti.DiscMonodromy
open RelativeBetti.Monodromy (punctured)
open AlgebraicBundle (Op FieldPoint)
open CurveTest.DiscGerm (K)
open scoped CurveTest CurveTest.DiscGerm
open BoundaryNearby (GoodN GoodF)
variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l:ℕ}{k:ℕ→ℤ}{T:MixedFlags.System P l k}{S:MixedFlags.System Q l k}
    (hd:MixedFlags.Accepted T D)(hg:MixedFlags.Accepted S E)(hw:Matches C T S)

variable (J:AlgebraicBundle.Chart E.image.M)(A:AlgebraicBundle.Chart D.image.M)
  (a:J.ring→ₐ[ℂ] K)(b:A.ring→ₐ[ℂ] K)
include hd hg hw
theorem fields (he:FieldPoint.ofMap J.U a ≫ i=FieldPoint.ofMap A.U b) :
    (GoodF S E J a ↔ GoodF T D A b) ∧ (GoodN S E J a ↔ GoodN T D A b) := by
  obtain ⟨G,rfl⟩ := models a
  obtain ⟨H,rfl⟩ := models b
  have hu := (CurveTest.small G.analytic).and (BoundaryRegular.solutions G J.t (J.matrix E.image.F))
  have hv := (CurveTest.small H.analytic).and (BoundaryRegular.solutions H A.t (A.matrix D.image.F))
  have ht := corresponds _ G _ H he
  obtain ⟨r,⟨h,⟨Y⟩⟩,⟨h',⟨Z⟩⟩,e⟩ := (hu.and (hv.and (CurveTest.small ht))).exists
  let u : Frame E r := ⟨J,⟨G,h⟩,Y⟩
  let v : Frame D r := ⟨A,⟨H,h'⟩,Z⟩
  exact tests C u v T S hd hg hw fun z hz=>e z hz.1 hz.2

theorem disc {c:ℝ}(f:C(punctured c,Schemes.Point X))(hf:Meromorphic f) :
    Meromorphic ((points i).comp f) ∧
    (BoundaryMixed.C1 S E f ↔ BoundaryMixed.C1 T D ((points i).comp f)) ∧
    (BoundaryMixed.C2 S f ↔ BoundaryMixed.C2 T ((points i).comp f)) := by
  obtain ⟨J,G,hG⟩ := BoundaryMixed.chart E.image hf
  obtain ⟨A,H,hH⟩ := chart D (FieldPoint.ofMap J.U G.germ ≫ i)
  have he : Near ((points i).comp f) A.U H := by
    filter_upwards [hG,corresponds _ G _ H hH.symm] with z hz hh hw
    exact (congrArg (Schemes.along i) (hz hw)).trans hh
  obtain ⟨hu,hv⟩ := fields C hd hg hw J A _ _ hH.symm
  have hp:=BoundaryNearby.disc S E hg J G f hG
  have hq:=BoundaryNearby.disc T D hd A H _ he
  exact ⟨⟨_,_,he⟩,hp.1.trans (hu.trans hq.1.symm),hp.2.trans (hv.trans hq.2.symm)⟩

theorem ascends : BoundaryMixed.Both T D → BoundaryMixed.Both S E := by
  intro hh r f hf
  obtain ⟨hv,ha,hb⟩ := disc C hd hg hw f hf
  exact (and_congr ha hb).mpr (hh _ _ hv)

variable [LocallyOfFiniteType i.left]
theorem above (hx:(FieldPoint.ofMap A.U b).center∈range i.left) :
    ∃(U:AlgebraicBundle.Chart E.image.M)(v:U.ring→ₐ[ℂ] K),
      (GoodF S E U v ↔ GoodF T D A b) ∧ (GoodN S E U v ↔ GoodN T D A b) := by
  obtain ⟨m,f,hf⟩ := (BoundaryPuiseux.lift i _).mpr hx
  obtain ⟨U,G,hG⟩ := chart E f
  have he : FieldPoint.ofMap U.U G.germ ≫ i=FieldPoint.ofMap A.U ((BoundaryPuiseux.change m).comp b) := by
    rw [hG,hf,FieldPoint.ofMap,FieldPoint.ofMap,Schemes.spec_comp]
    exact (Category.assoc _ _ (enter A.U)).symm
  obtain ⟨hf,hn⟩ := fields C hd hg hw U A _ _ he
  obtain ⟨hf',hn'⟩ := BoundaryOverlap.ramify T D hd A b (Alteration.Clusters.common m)
  exact ⟨U,G.germ,hf.trans hf'.symm,hn.trans hn'.symm⟩

end d29map

/-!
## Joint descent from a family covering a Zariski dense open
-/

section d29family

open scoped Classical AlgebraicGeometry Schemes
open BoundaryInvariance
open Hodge (CoverFrame upper Vec)
open MixedInverseImage (base)
open HodgeWeights (Flag)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
  {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
open RelativeBetti.DiscMonodromy
open RelativeBetti.Monodromy (punctured)
open AlgebraicBundle (Op FieldPoint)
open CurveTest.DiscGerm (K)
open scoped CurveTest CurveTest.DiscGerm
open BoundaryNearby (GoodN GoodF)
variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l:ℕ}{k:ℕ→ℤ}{T:MixedFlags.System P l k}{S:MixedFlags.System Q l k}
    (hd:MixedFlags.Accepted T D)(hg:MixedFlags.Accepted S E)(hw:Matches C T S)

open BoundaryMixed (MeromorphicTest Both)
open BoundaryOverlap (Weights)

/-- An actual compatible family with the induced flags. -/
structure Source (T:MixedFlags.System P l k) where
  X : Schemes.Space
  [smooth : Smooth X.hom]
  map : X⟶Y
  [finiteType : LocallyOfFiniteType map.left]
  Q : Pair X
  s : ℤ
  E : PerversePeriods.Realization Q s
  S : MixedFlags.System Q l k
  C : GeometricComparison.Compatible P Q map
  accept : MixedFlags.Accepted S E
  matchFlags : Matches C T S
attribute [instance] Source.smooth Source.finiteType

def Result (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(U:Set (Source T)) :=
  (MeromorphicTest T D ↔ ∀A∈U,MeromorphicTest A.S A.E) ∧
  (Weights T ↔ ∀A∈U,Weights A.S) ∧
  (Both T D ↔ ∀A∈U,Both A.S A.E)

include hd in
theorem criterion (U:Set (Source T))(V:Set Y.left)(ho:IsOpen V)(hv:Dense V)
    (hc:∀x∈V,∃A∈U,x∈range A.map.left) : Result T D U := by
  have pull (A:Source T)(c:ℝ)(f:C(punctured c,Schemes.Point A.X))(hf:Meromorphic f) :=
    disc A.C hd A.accept A.matchFlags f hf
  have read (J:AlgebraicBundle.Chart D.image.M)(c:ℝ)(γ:CurveTest.Arc J.ring c)
      (hγ:BoundaryDense.On D J V c γ) :
      ∃A∈U,∃(L:AlgebraicBundle.Chart A.E.image.M)(b:L.ring→ₐ[ℂ]K),
        (GoodF A.S A.E L b ↔ GoodF T D J γ.germ) ∧ (GoodN A.S A.E L b ↔ GoodN T D J γ.germ) := by
    obtain ⟨A,hA,hg⟩ := hc _ hγ
    exact ⟨A,hA,above A.C hd A.accept A.matchFlags J _ hg⟩
  obtain ⟨hF,hN⟩ := BoundaryDense.criterion T D hd V ho hv
  have f : MeromorphicTest T D ↔ ∀A∈U,MeromorphicTest A.S A.E := by
    refine ⟨fun g A _ c f hf=>(pull A c f hf).2.1.mpr (g _ _ (pull A c f hf).1),fun h=>hF.mpr fun J c γ hγ=>?_⟩
    obtain ⟨A,hA,L,b,ha,_⟩ := read J c γ hγ
    exact ha.mp ((BoundaryOverlap.field_tests _ _ A.accept).1.mp (h A hA) L b)
  have w : Weights T ↔ ∀A∈U,Weights A.S := by
    refine ⟨fun g A _ c f hf=>(pull A c f hf).2.2.mpr (g _ _ (pull A c f hf).1),fun h=>hN.mpr fun J c γ hγ=>?_⟩
    obtain ⟨A,hA,L,b,_,ha⟩ := read J c γ hγ
    exact ha.mp ((BoundaryOverlap.field_tests _ _ A.accept).2.mp (h A hA) L b)
  refine ⟨f,w,fun g A _=>ascends A.C hd A.accept A.matchFlags g,fun h r δ hδ=>?_⟩
  exact ⟨f.mpr (fun A hA c γ hγ=>(h A hA c γ hγ).1) r δ hδ,w.mpr (fun A hA c γ hγ=>(h A hA c γ hγ).2) r δ hδ⟩

include hd hg hw in
theorem descends [LocallyOfFiniteType i.left](hv:Dense (interior (range i.left))) :
    (MeromorphicTest T D ↔ MeromorphicTest S E) ∧ (Weights T ↔ Weights S) ∧ (Both T D ↔ Both S E) := by
  let A:Source T := ⟨X,i,Q,s,E,S,C,hg,hw⟩
  have ht := criterion hd {A} _ isOpen_interior hv fun _ hx=>⟨A,mem_singleton _,interior_subset hx⟩
  simpa only [Result,forall_mem_singleton] using ht

end d29family

end
end SharpPeriods.BoundaryMaps
