module

public import PeriodDeligneMultipleModel

@[expose] public section

/-! # The comparison of intrinsic mixed systems -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveFamilyDescent
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type} {B:ι→Family K}

open DeligneMultipleModel (Presentation)
open DeligneCurveVariationRange (Outcome All)
open DeligneFamilyMap (Result arrow)
variable {A} [Curves A] [∀i,Curves (B i)] [IsSeparated A.p.left] [∀i,IsSeparated (B i).p.left]
    (T:Presentation A B)
variable [Fintype ι] {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:T.J.supports (range g.left))
    (w:∀i,(B i).supports (range g.left)) (s:∀x,Ready (T.f x) (T.J.mark x))
abbrev tests (n:ℕ) := fun i => arrow g (w i) v n (T.u i).arrow
include s
theorem compatible (n:ℕ) :
    SaitoDiagrams.Tests (tests T g v w (n+1)) (structureOn T.J g v (n+1))
      (fun i => structureOn (B i) g (w i) (n+1)) := by
  refine ⟨fun x => le_bot_iff.mp ?_,fun i =>
    DeligneFamilyMap.maps g (w i) v _ _ (DeligneCurveBase.maps (T.u i) _)⟩
  intro z hz
  apply (Submodule.mem_bot _).mpr
  obtain ⟨t,rfl⟩:=(T.J.transfer g (n+1) x).surjective z
  have a:t=0:=T.detects (original g x) (s _) n t fun i => by
    apply ((B i).transfer g (n+1) x).injective
    have e:(tests T g v w (n+1) i).field x (T.J.transfer g (n+1) x t)=0:=(Submodule.mem_iInf _).mp hz i
    exact (DeligneFamilyMap.commutes g (w i) v (n+1) (T.u i).arrow x t).symm.trans
      (e.trans ((B i).transfer g (n+1) x).map_zero.symm)
  exact (congrArg (T.J.transfer g (n+1) x) a).trans (T.J.transfer g (n+1) x).map_zero


include v in
theorem transfer {n a d l} (r:∀i,Result g (B i) (n+1) (w i) (mixed (B i) (n+1)) a d l) :
    Result g A (n+1) h (mixed A (n+1)) a d l := by
  apply DeligneFamilyMap.quotient g h v (n+1) T.insert.arrow
    (DeligneCurveBase.maps T.insert _) (fun x => T.onto x n)
  let b:=compatible T g v w s n
  cases a
  · exact b.has (fun _ => le_rfl) r
  exact b.both (fun _ => le_rfl) r

include v in
theorem outcome {c:ι→Prop} (r:∀i,Outcome (B i) g (w i) (c i)) : Outcome A g h (∀i,c i) where
  first:=transfer T g h v w s (n:=0) (a:=false) (d:=0) (l:=2) fun i => (r i).first
  admissible u:=transfer T g h v w s (n:=0) (a:=true) (d:=0) (l:=2) fun i => (r i).admissible (u i)
  second:=transfer T g h v w s (n:=1) (a:=true) (d:=2) (l:=1) fun i => (r i).second

end SharpPeriods.DeligneCurveFamilyDescent


end

/-! ## Variation for singular relative curve families -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveFamilyDescent
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type} {B:ι→Family K}

open DeligneMultipleModel (Presentation)
open DeligneCurveVariationRange (Outcome All)
open DeligneFamilyMap (Result arrow)
variable {A} [Curves A] [∀i,Curves (B i)] [IsSeparated A.p.left] [∀i,IsSeparated (B i).p.left]
    (T:Presentation A B)
def Piecewise (A:Family K) [Curves A] [IsSeparated A.p.left] (c:Prop) (U:Piece (affine K)) :=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom)
    (h:A.supports V.support),@Site.piece _ V hs=U ∧ All A V.enter h c
def Stratified (A:Family K) [Curves A] [IsSeparated A.p.left] (c:Prop) :=
  ∃D:Partition (affine K) univ,∀U∈D.pieces,Piecewise A c U
variable [Finite ι] [∀i,SmoothOfRelativeDimension 1 (B i).p.left] (p:∀i,Proper (B i))
include T p in
theorem generic : Generic (Piecewise A (∀i,Local (B i).p))
    (fun V => (∀i,(B i).supports V) ∧ A.supports V ∧ T.J.supports V) := by
  let := Fintype.ofFinite ι
  intro Q h
  obtain ⟨W,⟨V,m,s,u,rfl,b⟩,U,hU,eU⟩:=DeligneSmoothCurveVariations.generic B p Q h.1
  have e:V.support⊆Q.support:=eU.subset.trans inter_subset_right
  have a:=h.2.1.mono (preimage_mono e)
  have t:=h.2.2.mono (preimage_mono e)
  exact ⟨_,⟨V,m,s,a,rfl,(outcome T V.enter a t u (fun x => T.ready x p) b).all⟩,U,hU,eU⟩

omit [∀i,Curves (B i)] in
include T p in
theorem unconditional : Stratified A (∀i,Local (B i).p) := by
  have b i:=DeligneCurveBase.smooth (B i) (fun x => (p i x).2)
  obtain ⟨D,r⟩:=(generic T p).all
    ((DeligneSmoothCurveVariations.many (P:=fun i => (B i).supports) (fun i => selectable (B i).p (B i).i)).both
      ((selectable A.p A.i).both (selectable T.J.p T.J.i)))
  exact ⟨D,fun U e => (r U e).1⟩

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {A:Family K}
    {ι:Type} {B:ι→Family K} [Curves A] [IsSeparated A.p.left] [∀i,IsSeparated (B i).p.left]
    (_:Presentation A B) [Finite ι] [∀i,SmoothOfRelativeDimension 1 (B i).p.left],
    (∀i,Proper (B i)) → Stratified A (∀i,Local (B i).p)
theorem verified : Claims:=@unconditional

end SharpPeriods.DeligneCurveFamilyDescent
