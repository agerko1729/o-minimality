module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import PeriodBoundaryDense.Jets

@[expose] public section

/-!
# Dense-open algebraic detection and dominant logarithmic presentations
-/

namespace SharpPeriods.BoundaryDense

open Set Function Filter Topology CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryRegular

set_option autoImplicit false

noncomputable section

/-!
## Disc tests detected by algebraic arcs on any dense open
-/

section d28open

open BoundaryMixed AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)

open BoundaryCyclic (cover)
open BoundaryNearby (GoodF GoodN)
variable (a:J.ring→ₐ[ℂ]K){e:ℕ}[NeZero e]

variable (W:Set X.left)(ho:IsOpen W)(hd:Dense W)

include ho hd in
theorem basic [IsDomain J.ring] :
    ∃q:J.ring,q≠0 ∧ ∀a:J.ring→ₐ[ℂ]K,a q≠0 → (FieldPoint.ofMap J.U a).center∈W := by
  let _:=Algebra.FiniteType.isNoetherianRing ℂ J.ring
  let V:Set (PrimeSpectrum J.ring) := (enter J.U).left ⁻¹' W
  have hv : IsOpen V := ho.preimage (enter J.U).left.continuous
  have hh : Dense V := hd.preimage (enter J.U).left.isOpenEmbedding.isOpenMap
  obtain ⟨z,hz⟩ := hh.nonempty
  obtain ⟨S,hS⟩ := Schemes.finite_basic hv
  obtain ⟨q,hq,h⟩ := (hS z).mp hz
  exact ⟨q,fun he=>h (he.symm ▸ z.asIdeal.zero_mem),fun a ha=>
    (hS _).mpr ⟨q,hq,(RelativeBetti.DiscMonodromy.basic a q).mpr ha⟩⟩

def On (b:ℝ) (γ:Arc J.ring b) := (FieldPoint.ofMap J.U γ.germ).center∈W

include ho in
theorem located (b:ℝ)(γ:Arc J.ring b) :
    On D J W b γ ↔ ∀ᶠ z in 𝓝[≠] (0:ℂ),Schemes.origin (Op.point J.U (γ.point z))∈W := by
  have eqn := agrees_open J.U (BoundaryTesting.germ γ) ho
  rw [BoundaryTesting.same] at eqn
  exact ⟨fun hw=>eqn.mono fun _ he=>he.mpr hw,
    fun hw=>let ⟨_,hx,he⟩:=(hw.and eqn).exists;he.mp hx⟩

include h ho hd in
theorem detect :
    ∃(C:AlgebraicBundle.Chart D.image.M)(b:ℝ)(γ:Arc C.ring b),On D C W b γ ∧
      (GoodF T D J a ↔ GoodF T D C γ.germ) ∧ (GoodN T D J a ↔ GoodN T D C γ.germ) := by
  let v:=FieldPoint.ofMap J.U a
  obtain ⟨C,hC,hA⟩ := GeometricAffine.integral_chart D.image.M v.center
  let _ := hA
  let u:=v.onRing C.U hC
  have hb : FieldPoint.ofMap J.U a=FieldPoint.ofMap C.U u := (Over.OverMorphism.ext (v.factors C.U hC)).symm
  obtain ⟨f,w⟩ := BoundaryOverlap.intrinsic T D h J C a u hb
  obtain ⟨q,hq,hh⟩ := basic D C W ho hd
  obtain ⟨s,he,⟨Q⟩⟩ := frame D C u
  let _ := he
  obtain ⟨c,γ,hγ,_,ht,hw⟩ := outside T D h C u Q q hq
  exact ⟨C,c,γ,hh _ hγ,f.trans ht,w.trans hw⟩

def HodgeTest := ∀(C:AlgebraicBundle.Chart D.image.M)(b:ℝ)(γ:Arc C.ring b),
  On D C W b γ → GoodF T D C γ.germ
def WeightTest := ∀(C:AlgebraicBundle.Chart D.image.M)(b:ℝ)(γ:Arc C.ring b),
  On D C W b γ → GoodN T D C γ.germ
include h ho hd in
theorem criterion :
    (BoundaryMixed.MeromorphicTest T D ↔ HodgeTest T D W) ∧ (BoundaryOverlap.Weights T ↔ WeightTest T D W) := by
  rw [(BoundaryOverlap.field_tests T D h).1,(BoundaryOverlap.field_tests T D h).2]
  refine ⟨⟨fun g C _ γ _=>g C γ.germ,fun g C u=>?_⟩,⟨fun g C _ γ _=>g C γ.germ,fun g C u=>?_⟩⟩
  · obtain ⟨B,c,γ,hγ,e,_⟩ := detect T D h C u W ho hd
    exact e.mpr (g B c γ hγ)
  obtain ⟨B,c,γ,hγ,_,e⟩ := detect T D h C u W ho hd
  exact e.mpr (g B c γ hγ)

end d28open

/-!
## The interior of a dense locally constructible set is dense
-/

section d28construct

open scoped Classical
variable {A:Type}[TopologicalSpace A]{S:Set A}

def Refines (S:Set A) := ∀U:Set A,IsOpen U → U.Nonempty →
  ∃V:Set A,IsOpen V ∧ V.Nonempty ∧ V⊆U ∧ (V⊆S ∨ V⊆Sᶜ)

theorem refine_open (hs:IsConstructible S) : Refines S := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact s h _ =>
    intro U ho hn
    by_cases ht:(U∩s).Nonempty
    · exact ⟨_,ho.inter h,ht,inter_subset_left,Or.inl inter_subset_right⟩
    exact ⟨U,ho,hn,Subset.rfl,Or.inr fun x hu hx=>ht ⟨x,hu,hx⟩⟩
  | union s _ t _ h g =>
    intro U ho hn
    obtain ⟨V,hV,hv,hU,h₁|h₁⟩ := h U ho hn
    · exact ⟨V,hV,hv,hU,Or.inl (h₁.trans subset_union_left)⟩
    obtain ⟨W,hW,hw,hZ,h₂|h₂⟩ := g V hV hv
    · exact ⟨W,hW,hw,hZ.trans hU,Or.inl (h₂.trans subset_union_right)⟩
    exact ⟨W,hW,hw,hZ.trans hU,Or.inr fun _ hx hy=>hy.elim (h₁ (hZ hx)) (h₂ hx)⟩
  | compl s _ h =>
    intro U ho hn
    obtain ⟨V,hV,hv,hU,ht⟩ := h U ho hn
    exact ⟨V,hV,hv,hU,by simpa using ht.symm⟩

theorem dense_interior (hc:IsLocallyConstructible S)(hd:Dense S) : Dense (interior S) := by
  refine dense_iff_inter_open.mpr fun U ho ⟨x,hx⟩=>?_
  obtain ⟨V,hx',hv,hV⟩ := hc x
  let f := Subtype.val (p:=fun z=>z∈V)
  obtain ⟨W,hW,hw,hu,hs⟩ := refine_open hV (f ⁻¹' U) (ho.preimage continuous_subtype_val) ⟨⟨x,mem_of_mem_nhds hx'⟩,hx⟩
  have op : IsOpen (f '' W) := hv.isOpenMap_subtype_val W hW
  obtain ⟨y,hy,z,hz,rfl⟩ := hd.exists_mem_open op (hw.image _)
  have hh : f '' W ⊆ S := image_subset_iff.mpr (hs.resolve_right fun he=>he hz hy)
  exact ⟨_,hu hz,interior_maximal hh op ⟨z,hz,rfl⟩⟩

open AlgebraicGeometry CategoryTheory
variable {X Z:Schemes.Space}(i:Z⟶X)
theorem dense_cover [LocallyOfFinitePresentation i.left][QuasiCompact i.left]
    (hd:DenseRange i.left) : Dense (interior (range i.left)) :=
  dense_interior (by rw [←image_univ];exact i.left.isLocallyConstructible_image .univ) hd

end d28construct

/-!
## Descent of the normal-crossings criterion from dominant covers
-/

section d28main

open AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (i:Z⟶X)(j:Z⟶Y)
open BoundaryCyclic (cover)
open BoundaryNearby (GoodF GoodN centers)
open RationalEtale (Pt)
open BoundaryOverlap (Patch Covers Ranks Cones Weights Reads Result)
variable {T D i j} (𝓤:Set (Patch T D i j))

variable [LocallyOfFiniteType i.left] [UniversallyClosed Y.hom] [Mono j.left](hc:Covers 𝓤)
include h hc
theorem reads (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ]K) (hg:(FieldPoint.ofMap J.U a).center∈range i.left) :
    ∃U∈𝓤,∃(p:BoundaryCrossings.DiscPoint U.R)(m:Fin U.n→ℕ),U.M.toSystem.Order m p ∧ Reads J a U p m := by
  obtain ⟨s,f,hf⟩ := (BoundaryPuiseux.lift i _).mpr hg
  let e:=Alteration.Clusters.common s
  let _ : NeZero e := BoundaryPuiseux.cover_nonzero s
  obtain ⟨U,hU,p,m,hp,hm⟩ := BoundaryOverlap.reaches 𝓤 hc f
  obtain ⟨b,C,v,hj,hv,hr⟩ := U.read h p m hm
  have hb : b=f := Over.OverMorphism.ext ((cancel_mono j.left).mp (congrArg Over.Hom.left (hj.trans hp)))
  have ht : FieldPoint.ofMap J.U ((cover e).field.comp a)=FieldPoint.ofMap C.U v := by
    rw [←hv,hb,hf,FieldPoint.ofMap,FieldPoint.ofMap,Schemes.spec_comp]
    exact Category.assoc _ _ (enter J.U)
  have H := BoundaryOverlap.intrinsic T D h J C _ v ht
  have B := BoundaryOverlap.ramify T D h J a e
  exact ⟨U,hU,p,m,hm,B.1.trans (H.1.trans hr.1),B.2.trans (H.2.trans hr.2)⟩

theorem over_dense (hd:Dense (interior (range i.left))) : Result 𝓤 := by
  let V:=interior (range i.left)
  obtain ⟨hf,hn⟩:=criterion T D h V isOpen_interior hd
  obtain ⟨ha,hb⟩:=BoundaryOverlap.necessary h 𝓤
  have H : BoundaryMixed.MeromorphicTest T D ↔ Ranks 𝓤 := by
    refine ⟨ha,fun g=>hf.mpr fun J _ γ hγ=>?_⟩
    obtain ⟨U,hU,p,_,_,hr⟩ := reads h 𝓤 hc J _ (interior_subset hγ)
    exact hr.1.mpr (U.M.stable p (g U hU _))
  have N : Weights T ↔ Cones 𝓤 := by
    refine ⟨hb,fun g=>hn.mpr fun J _ γ hγ=>?_⟩
    obtain ⟨U,hU,p,m,hm,hr⟩ := reads h 𝓤 hc J _ (interior_subset hγ)
    exact hr.2.mpr (g U hU _ m (U.M.toSystem.contact m p hm))
  refine ⟨H,N,?_⟩
  rw [←H,←N]
  exact ⟨fun hh=>⟨fun c f v=>(hh c f v).1,fun c f v=>(hh c f v).2⟩,
    fun hh c f v=>⟨hh.1 c f v,hh.2 c f v⟩⟩

omit [LocallyOfFiniteType i.left] in
theorem dominant [LocallyOfFinitePresentation i.left] [QuasiCompact i.left]
    (hd:DenseRange i.left) : Result 𝓤 :=
  over_dense h 𝓤 hc (dense_cover i hd)

end d28main

/-!
## Dense-open algebraic detection and dominant logarithmic presentations
-/

section d28cert

open AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (i:Z⟶X)(j:Z⟶Y)
open BoundaryCyclic (cover)
open BoundaryNearby (GoodF GoodN centers)
open RationalEtale (Pt)
open BoundaryOverlap (Patch Covers Ranks Cones Weights Reads Result)
variable {T D i j} (𝓤:Set (Patch T D i j))

def Claims : Prop :=
  ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k),MixedFlags.Accepted T D →
    (∀(J:AlgebraicBundle.Chart D.image.M)[IsDomain J.ring](a:J.ring→ₐ[ℂ]K),
      (∃(e:ℕ)(_ : NeZero e),Nonempty (NilFrame D J a e)) ∧
      ∀(e:ℕ)[NeZero e](Q:NilFrame D J a e),
        (∀(n:ℕ)(π:Poly n→ₐ[ℂ]J.ring),Function.Surjective π →
          ∃j,∀b,Jet D J a b π j → Agreement T D J a Q b) ∧
        (∀q:J.ring,q≠0 → ∃(c:ℝ)(γ:Arc J.ring c),γ.germ q≠0 ∧ Agreement T D J a Q γ.germ)) ∧
    (∀V:Set X.left,IsOpen V → Dense V →
      (BoundaryMixed.MeromorphicTest T D ↔ HodgeTest T D V) ∧ (Weights T ↔ WeightTest T D V)) ∧
    ∀(Y Z:Schemes.Space)(i:Z⟶X)(j:Z⟶Y)[UniversallyClosed Y.hom][Mono j.left]
      (U:Set (Patch T D i j)),Covers U →
        ([LocallyOfFiniteType i.left] → Dense (interior (range i.left)) → Result U) ∧
        ([LocallyOfFinitePresentation i.left] → [QuasiCompact i.left] → DenseRange i.left → Result U)

theorem verified : Claims := fun _ _ _ _ D _ _ T h=>
  ⟨fun J _ a=>⟨frame D J a,fun _ _ Q=>⟨fun _ π=>jet T D h J a Q π,outside T D h J a Q⟩⟩,
    criterion T D h,fun _ _ _ _ _ _ U hu=>⟨fun v=>over_dense h U hu v,fun v=>dominant h U hu v⟩⟩

end d28cert

end
end SharpPeriods.BoundaryDense
