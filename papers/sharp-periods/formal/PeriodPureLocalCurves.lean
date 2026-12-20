module

public import PeriodPureLocalCurves.Families

@[expose] public section

/-! # A common smooth stratification for locally isotrivial punctured curves and their relative pairs -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureLocalCurves
open Schemes (Space Point along pull pr₁ pr₂ pullMap affine specMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product condition)
open IsotrivialCurves (square)
open PureUnordered (Split Constant Ready Omits)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

open GeometricStrata RelativeBetti.Geometric
open DeligneMarkedModel (restrict)
open DeligneMultipleMarks (Reduced simultaneous)
open DeligneMarkDichotomy (Dichotomy Full)
open DeligneIntrinsicFamilies (Proper)
open DeligneFamilyMap (Family)
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneCurveBase (Curves structureOn)
open PureGraphDescent (Models Absolute)
open PureGraphCurves (Result)
open DeligneArrows (replace enlarge)
open PureUnorderedStrata (M)
open Schemes (principal)
open IsotrivialCurves (Local)

structure Diagram (K:Type)[CommRing K][Algebra ℂ K] where
  A:Family K
  [sep:IsSeparated A.p.left]
  [smooth:SmoothOfRelativeDimension 1 A.p.left]
  U:Space
  [finite:LocallyOfFiniteType U.hom]
  [compact:CompactSpace U.left]
  j:U⟶A.X
  [immersion:IsOpenImmersion j.left]
  removes:Omits j A.i
  Z:Space
  t:Z⟶U
  [closed:IsClosedImmersion t.left]
  relative:PurePointed.Single (PurePointed.model A j t)
  local':Local A.p

attribute [instance] Diagram.sep Diagram.smooth Diagram.finite Diagram.compact Diagram.immersion Diagram.closed
abbrev Diagram.B (D:Diagram K):=PureUnorderedStrata.openFamily D.A D.j
abbrev Diagram.C (D:Diagram K):=PurePointed.model D.A D.j D.t

variable {J:Type} (D:J→Diagram K)
def Simultaneous (H:Set (affine K).left→Prop):=∃ W:Partition (affine K) univ,∀T∈W.pieces,
    H T.support ∧∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R)(hs:Smooth V.space.hom),
    @Site.piece _ V hs=T ∧∀i,Works (D i).A (D i).j (D i).t V

theorem partition [Finite J]{H:Set (affine K).left→Prop}(a:Selectable H):Simultaneous D H:=by
  let B:=fun i=>(D i).A
  have u i:IsSeparated (B i).p.left:=(D i).sep
  have v i:SmoothOfRelativeDimension 1 (B i).p.left:=(D i).smooth
  have q:Selectable (fun W=>∀i,(D i).B.supports W ∧(D i).C.supports W):=
    DeligneSmoothCurveVariations.many (fun i=>(selectable (D i).B.p (D i).B.i).both (selectable (D i).C.p (D i).C.i))
  obtain ⟨W,r⟩:=regular B (fun i=>(D i).local') (a.both q)
  refine ⟨W,fun T t=>?_⟩
  obtain ⟨⟨V,e,h,rfl,f⟩,s,x⟩:=r T t
  exact ⟨s,V,e,h,rfl,fun i=>works _ _ _ (D i).removes (D i).local' (D i).relative V (x i).1 (x i).2 (f i)⟩

end SharpPeriods.PureLocalCurves
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureLocalCurves
open Schemes (Space Point along pull pr₁ pr₂ pullMap affine specMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product condition)
open IsotrivialCurves (square)
open PureUnordered (Split Constant Ready Omits)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

open GeometricStrata RelativeBetti.Geometric
open DeligneMarkedModel (restrict)
open DeligneMultipleMarks (Reduced simultaneous)
open DeligneMarkDichotomy (Dichotomy Full)
open DeligneIntrinsicFamilies (Proper)
open DeligneFamilyMap (Family)
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneCurveBase (Curves structureOn)
open PureGraphDescent (Models Absolute)
open PureGraphCurves (Result)
open DeligneArrows (replace enlarge)
open PureUnorderedStrata (M)
open Schemes (principal)
open IsotrivialCurves (Local)
open PureUnorderedStrata (Decision stratum whole openFamily Conclusion)
open PurePointed (model Single All)
variable (A:Family K) [LocallyOfFiniteType U.hom][CompactSpace U.left](j:U⟶A.X)[IsOpenImmersion j.left]
local notation "B" => openFamily A j

variable [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left](l:Omits j A.i)
    (d:Local A.p)(t:Z⟶U)[IsClosedImmersion t.left]
local notation "C" => model A j t

include d l in
theorem curvesAndMarks (a:Single C):PureUnorderedStrata.Stratified A j ∧PurePointed.Stratified A j t:=by
  let D:Diagram K:=⟨A,U,j,l,Z,t,a,d⟩
  have b:=curves A j d
  have v:=PureUnorderedStrata.separated A j
  have c:Curves C:=⟨b.small⟩
  have w:IsSeparated (C).p.left:=v
  obtain ⟨W,r⟩:=partition (fun _:Unit=>D) (selectable (B).p (B).i)
  have both (P)(q:P∈W.pieces):PureUnorderedStrata.Piecewise A j P ∧PurePointed.Joint A j t P:=by
    obtain ⟨_,V,m,h,rfl,s⟩:=r P q
    obtain ⟨_,_,_,_,x,y,e,g,k⟩:=s ()
    exact ⟨⟨V,m,h,x,rfl,e,g⟩,⟨V,m,h,x,y,rfl,g,k⟩⟩
  exact ⟨⟨b,v,W,fun P e=>(both P e).1⟩,⟨b,v,c,w,W,fun P e=>(both P e).2⟩⟩

include d l in
theorem openCurves:PureUnorderedStrata.Stratified A j:=by
  let t:=PureAtlas.mark U
  have u:Single (model A j t):=PurePointed.mono _ (fun x _ _=>
    isEmptyElim (Schemes.origin (show Point (PureAtlas.void U) from x)))
  exact (curvesAndMarks A j l d t u).1

include d in
theorem complement:PureUnorderedStrata.Stratified A (PureUnordered.inclusion A.i):=
  openCurves A _ (PureUnordered.removed A.i) d

structure Claims :Prop where
  lift:∀{U:Space}{K:Type}[CommRing K][Algebra ℂ K][Algebra.FiniteType ℂ K][IsDomain K]
    (u:U⟶affine K)[LocallyOfFiniteType u.left],origin (K:=K)∈range u.left→
    ∃r:K,r≠0 ∧∀b:K,r∣b→b≠0→Multisection u b
  simultaneous:∀{K:Type}[CommRing K][Algebra ℂ K][Algebra.FiniteType ℂ K]{J:Type}
    (D:J→Diagram K)[Finite J]{H:Set (affine K).left→Prop},Selectable H→Simultaneous D H
  curves:∀{K:Type}[CommRing K][Algebra ℂ K][Algebra.FiniteType ℂ K](A:Family K)
    [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left],Local A.p→
    PureUnorderedStrata.Stratified A (PureUnordered.inclusion A.i)
  marked:∀{U Z:Space}{K:Type}[CommRing K][Algebra ℂ K][Algebra.FiniteType ℂ K](A:Family K)
    [LocallyOfFiniteType U.hom][CompactSpace U.left](j:U⟶A.X)[IsOpenImmersion j.left]
    [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left],Omits j A.i→Local A.p→
    ∀(t:Z⟶U)[IsClosedImmersion t.left],Single (model A j t)→
    PureUnorderedStrata.Stratified A j ∧PurePointed.Stratified A j t

theorem verified:Claims:=⟨@multisection,@partition,@complement,@curvesAndMarks⟩
end SharpPeriods.PureLocalCurves
