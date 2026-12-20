module

public import PeriodDeligneOpenCurveProducts

@[expose] public section

/-! # Mixed systems on a singular family via its source curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFixedCurves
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
variable {ι:Type}

open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)


open DeligneIntegralMarks (Integral)
open DeligneMultipleMarks (Reduced)
open DeligneOpenCurveSystems (reduced)

open DeligneCurveSources (Source All start length)
open DeligneProductSheets (standard model source sheet ready)
variable [Curves A] [IsSeparated A.p.left] {C:ι→Family K}
    [∀i,Curves (C i)] [∀i,IsSeparated (C i).p.left] (T:Presentation A C)
    [Fintype ι] {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:T.J.supports (range g.left))
    (w:∀i,(C i).supports (range g.left)) (s:∀x,Ready (T.f x) (T.J.mark x))
include v s in
theorem transfer (n d l:ℕ) (r:∀i,Admissible (structureOn (C i) g (w i) (n+1)) d l) :
    Admissible (structureOn A g h (n+1)) d l := by
  let b:=DeligneCurveFamilyDescent.compatible T g v w s n
  have t:Admissible (structureOn T.J g v (n+1)) d l:=b.admissible r
  let f:=T.insert.arrow
  exact DeligneOpenCurveSystems.projects (DeligneFamilyMap.arrow g h v (n+1) f)
    (DeligneFamilyMap.maps g h v (n+1) f (DeligneCurveBase.maps T.insert _))
    (DeligneFamilyMap.onto g h v (n+1) f (fun x => T.onto x n)) t

include v s in
theorem pass (r:∀i,All (C i) g (w i)) : All A g h := by
  rintro (_ | k)
  · exact (DeligneCurveVariationRange.zero A g h).2
  exact transfer T g h v w s k _ _ (fun i=>r i (k+1))

end SharpPeriods.DeligneFixedCurves


end

/-! ## Full intrinsic variation on every fixed algebraic curve with arbitrary moving marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFixedCurves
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
variable {ι:Type}

open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)


open DeligneIntegralMarks (Integral)
open DeligneMultipleMarks (Reduced)
open DeligneOpenCurveSystems (reduced)

open DeligneCurveSources (Source All start length)
open DeligneProductSheets (standard model source sheet ready)
def Piecewise (A:Family K) [Curves A] [IsSeparated A.p.left] (U:Piece (affine K)) :=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom)
    (u:A.supports V.support),@Site.piece _ V hs=U ∧ All A V.enter u
def Stratified (A:Family K) [Curves A] [IsSeparated A.p.left] (H:Set (affine K).left→Prop) :=
  ∃D:Partition (affine K) univ,∀U∈D.pieces,Piecewise A U ∧ H U.support
def Concludes (A:Family K) := ∃ (_:Curves A) (_:IsSeparated A.p.left),
  ∀{H:Set (affine K).left→Prop},Selectable H → Stratified A H

variable [Curves A] [IsSeparated A.p.left] {C:ι→Family K}
    (T:Presentation A C) [Finite ι] (s:∀x,Ready (T.f x) (T.J.mark x)) (e:∀j,Source (C j))
include s e in
theorem presentation {H:Set (affine K).left→Prop} (h:Selectable H) : Stratified A H := by
  let:=Fintype.ofFinite ι
  obtain ⟨_,_,D,r⟩:=DeligneOpenCurveProducts.simultaneous C e
    ((selectable A.p A.i).both ((selectable T.J.p T.J.i).both h))
  refine ⟨D,fun U t=>?_⟩
  obtain ⟨⟨V,m,q,w,rfl,z⟩,u,v,a⟩:=r U t
  exact ⟨⟨V,m,q,u,rfl,pass T V.enter u v w s z⟩,a⟩

omit [Curves A] [IsSeparated A.p.left] in
theorem covers [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (d:Product A.p X) (a:Small X) (R:DeligneCurveSheets.Sheets (∅:Mark X)) [∀i,IsFinite (R.f i).left] :
    Concludes A := by
  have:=DeligneProductSheets.separated d
  have:=DeligneConstantCurves.curves d a
  let j (i:R.I):Source (source d R i):=⟨R.U i,R.D i,sheet d R i⟩
  refine ⟨inferInstance,inferInstance,?_⟩
  intro H h
  exact presentation (model d R) (ready d R) j h

omit [Curves A] [IsSeparated A.p.left] in
theorem unconditional [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (d:Product A.p X) (a:Small X) : Concludes A :=covers d a (standard a)

def Claims:=∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {X:Space} {A:Family K}
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] (_:Product A.p X),
    Small X → Concludes A
theorem verified : Claims:=by
  intro _ _ _ _ _ _ _ _ _ d a
  exact unconditional d a
end SharpPeriods.DeligneFixedCurves
