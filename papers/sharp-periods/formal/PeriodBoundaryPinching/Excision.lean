module

public import PeriodBoundaryPinching.Moving
public import PeriodDeligneExcision
public import PeriodDeligneFiniteMarks
public import PeriodDeligneRationalCurves.Source

@[expose] public section

/-!
# Integral excision for the normalized moving pair
-/

namespace SharpPeriods.BoundaryPinching

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## Descending neighborhood deformations through a finite pinching
-/

section d32deform

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

open Hyperdescent (Deforms Deformation)
open unitInterval

theorem closed_singletons [T1Space X]{f:X→Y}(hc:IsClosedMap f)(hs:Surjective f) : T1Space Y := by
  refine ⟨fun y=>?_⟩
  obtain ⟨x,rfl⟩:=hs y
  rw [←image_singleton]
  exact hc _ isClosed_singleton

theorem fixed {A U W:Set X}[DiscreteTopology A](H:Deformation A U W)(t:I)(x:U)(hx:x.val∈A) :
    H.H (t,x)=x.val := by
  let q:I→A:=fun u=>⟨H.H (u,x),H.relative u x hx⟩
  have h:Continuous q:=(H.H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  exact (congrArg Subtype.val (isPreconnected_univ.constant h.continuousOn (mem_univ t) (mem_univ 0))).trans (H.start x)

/-- If all identifications occur inside a discrete subset, a neighborhood deformation there
is stationary on every point over a multiple fiber and hence descends. -/
theorem deformation (f:C(X,Y))(hf:IsProperMap f)(hs:Surjective f) {B:Set Y}
    (hu:DeligneExcision.UniqueAway f B) [DiscreteTopology ↥(f ⁻¹' B)] (hd:Deforms (f ⁻¹' B)) :
    Deforms B := by
  obtain ⟨U,hU,he,⟨H⟩⟩:=hd
  let V:=(f '' Uᶜ)ᶜ
  have ho:IsOpen V:=(hf.isClosedMap _ hU.isClosed_compl).isOpen_compl
  have hb:B⊆V:=by
    rintro _ hy ⟨x,hx,rfl⟩
    exact hx (he hy)
  let A:=f ⁻¹' V
  let q:A→V:=V.restrictPreimage f
  have hq:Surjective q:=by
    rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩:=hs x
    exact ⟨⟨v,hx⟩,rfl⟩
  choose j hj using hq
  have hv:A⊆U:=fun x hx=>by_contra fun h=>hx ⟨x,h,rfl⟩
  let r:A→U:=fun x=>⟨x.val,hv x.2⟩
  have hr:Continuous r:=continuous_subtype_val.subtype_mk _
  let L:I×V→Y:=fun z=>f (H.H (z.1,r (j z.2)))
  have eqn (y:V) : f (r (j y)).val=y.val:=congrArg Subtype.val (hj y)
  have hx (t:I)(x:A) : L (t,q x)=f (H.H (t,r x)):=by
    change f (H.H (t,r (j (q x))))=_
    by_cases h:f x.val∈B
    · rw [fixed H _ _ (show f (r (j (q x))).val∈B by rw [eqn];exact h),fixed H t (r x) h]
      exact eqn _
    rw [show r (j (q x))=r x from Subtype.ext ((hu _ h).unique (eqn _) rfl)]
  have hπ:IsQuotientMap (Prod.map (id:I→I) q):=by
    apply quotient (isProperMap_id.prodMap (hf.restrictPreimage _))
    rintro ⟨t,y⟩
    exact ⟨(t,j y),Prod.ext rfl (hj y)⟩
  have hl:Continuous L:=by
    apply hπ.continuous_iff.mpr
    rw [show L ∘ Prod.map id q=fun z=>f (H.H (z.1,r z.2)) from funext fun z=>hx _ _]
    exact f.continuous.comp (H.H.continuous.comp (continuous_fst.prodMk (hr.comp continuous_snd)))
  refine ⟨V,ho,hb,⟨⟨⟨L,hl⟩,fun y=>(congrArg f (H.start _)).trans (eqn y),
    fun y=>H.finish (r (j y)),fun _ _=>mem_univ _,fun t y hy=>H.relative t (r (j y)) ?_⟩⟩⟩
  change f (r (j y)).val∈B
  rw [eqn];exact hy

end d32deform

/-!
## Integral excision for the normalized moving pair
-/

section d32excise

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

variable {m n:ℕ}{F:MarkedMotion.Family S n m}{B:Family S X}

open scoped Schemes
open Hyperdescent (Deforms)
open RelativeBetti.BaseChange

theorem finite_deforms {R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R]
    {V:Set (Schemes.Point (Schemes.affine R))}(h:V.Finite) : Deforms V:=by
  let _:=DeligneNormalization.affine_type R
  let _:=affine_t2 R
  obtain ⟨J,rfl⟩:=DeligneRationalCurves.closed h
  let _:=DeligneNormalization.cut_closed J
  let i:=Schemes.cut J
  let _:=IntegralChains.of_closed i
  let _:=IntegralChains.compact i
  exact DeligneModification.retract (Marked.deforms (fun C=>Padding.image_valid C i)
    (fun C=>Padding.image_valid C i) (Schemes.closed_embedding i).isClosed_range)

theorem deforms {a:Fin n→ℂ}{b:Fin (m+1)→ℂ}(h:MarkedLine.Distinct a b)
    {V:Set (MarkedLine.Line a)}(hv:V.Finite) : Deforms V:=by
  let p:=DeligneLineHodge.poles h
  let e:=DeligneNormalizedLine.homeomorph p
  let _:=p.smooth
  exact (finite_deforms (hv.image e)).homeo e.symm (fun x=>by
    exact ⟨fun ⟨y,hy,g⟩=>by rw [←g,e.symm_apply_apply];exact hy,fun h=>⟨e.symm x,h,e.apply_symm_apply x⟩⟩)

namespace Labeled
variable (q:Labeled F B)(x:S)
theorem finite : (q.big x).Finite:=finite_range _
include q in
theorem separated : T1Space (B.bundle.space x):=closed_singletons (fiber_proper _ q.proper x).isClosedMap (q.onto x)

theorem integral (k:ℕ) : IsIso ((RelativeBetti.integral k).map (q.normalize.pair x)):=by
  let f:=q.normal x
  let a:=small (B:=F.space) x
  let b:=q.big x
  have he:a=f ⁻¹' b:=Set.ext fun z=>(q.hits x z).symm
  have hfin:a.Finite:=by
    refine (finite_range ((F.distinct x).mark)).subset ?_
    rintro z ⟨i,hi⟩
    exact ⟨i,Subtype.ext hi.symm⟩
  let _:=q.separated x
  let _ : Finite ↥(f ⁻¹' b) := (he ▸ hfin).to_subtype
  have hf:IsProperMap f:=fiber_proper _ q.proper x
  have ha:Deforms a:=deforms (F.distinct x) hfin
  have hb:=deformation f hf (q.onto x) (q.outside x) (he ▸ ha)
  rw [q.normal_eq]
  exact DeligneExcision.closed f hf.isClosedMap (q.outside x) (q.finite x).isClosed hb ha he (fun z h=>(q.hits x z).mpr h) k

theorem onto_pull : Surjective (RelativeBetti.pull 1 (q.addMarks.pair x)):=by
  let _:=q.separated x
  let _:= (q.finite x).to_subtype
  let _:= ((q.finite x).subset (q.inside x)).to_subtype
  rw [q.add_eq]
  intro v
  obtain ⟨u,rfl⟩:=(backward 1 (B.iso x)).surjective v
  obtain ⟨a,ha⟩:=DeligneFiniteMarks.surjective (q.inside x) u
  refine ⟨a,?_⟩
  exact (BettiModel.compound (B.iso x).hom (DeligneFiniteMarks.arrow (q.inside x)) 1 a).trans
    (congrArg (backward 1 (B.iso x)) ha)
end Labeled

end d32excise

end
end SharpPeriods.BoundaryPinching
