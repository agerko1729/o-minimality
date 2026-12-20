module

public import PeriodPureLocalCurves.Trivialization

@[expose] public section

/-! # Absolute and pointed cohomology under local isotriviality -/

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

theorem curves [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left](d:Local A.p):Curves B:=by
  have c:=DeligneCurveBase.smooth A (fun x=>((proper A d) x).2)
  refine ⟨fun x=>?_⟩
  let t:=specMap x
  let f:=Schemes.fiberMap A.p t j
  have q:IsPullback (Schemes.fiber A.p t).hom (Schemes.inclusion A.p t).left t.left A.p.left:=
    (IsPullback.of_hasPullback _ _).flip
  have v:IsPullback f.left (Schemes.inclusion (j≫A.p) t).left (Schemes.inclusion A.p t).left j.left:=by
    apply IsPullback.of_right _ (congrArg Over.Hom.left (Schemes.fiberMap_fac A.p t j)) q
    rw [(Schemes.fiberMap A.p t j).w,←Over.comp_left]
    exact (IsPullback.of_hasPullback _ _).flip
  have:IsOpenImmersion f.left:=IsOpenImmersion.of_isPullback v.flip inferInstance
  exact f.left.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans (c.small x)

variable (V:Site (affine K)) (w:Omits j A.i)[Smooth V.space.hom]

include w in
theorem decidePiece (d:Split (pr₂ A.p V.enter))(r:Reduced A V):Decision A j V:=by
  have l:=w.pull A.p V.enter
  rcases r with r|⟨⟨D⟩⟩
  · left
    refine ⟨fun x=>?_⟩
    have t:=l.le (mem_range_self x)
    apply t
    exact (whole _ r).ge (mem_univ _)
  right
  have:=PureUnordered.immersion A.p V.enter j
  have:LocallyOfFiniteType (pull (j≫A.p) V.enter).hom:=(stratum A j V).finite
  have:CompactSpace (pull (j≫A.p) V.enter).left:=(stratum A j V).compact
  have k:Omits (pullMap A.p V.enter j) D.j:=by rw [Omits,D.real];exact l
  have:PreconnectedSpace (affine V.R).left:=inferInstanceAs (PreconnectedSpace (PrimeSpectrum V.R))
  have y:Constant (D.j≫pr₂ A.p V.enter):=PureUnordered.connected _
  have g:Ready (pullMap A.p V.enter j≫pr₂ A.p V.enter):=PureUnordered.result _ _ k d y
  rw [Schemes.pullMap_snd] at g
  exact fun {_}=>g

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

variable (t:Z⟶U)[IsClosedImmersion t.left]
local notation "C" => model A j t

def Works (V:Site (affine K))[Algebra.IsStandardSmooth ℂ V.R][Smooth V.space.hom]:=
    ∃ (_:Curves B)(_ :IsSeparated (B).p.left)(_:Curves C)(_ :IsSeparated (C).p.left)
     (u:(B).supports V.support)(w:(C).supports V.support),Decision A j V ∧Conclusion B V u ∧All C V w

theorem works [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left](l:Omits j A.i)
    (d:Local A.p)(a:Single C)(V:Site (affine K))[Algebra.IsStandardSmooth ℂ V.R][Smooth V.space.hom]
    (x:(B).supports V.support)(y:(C).supports V.support)(f:Reduced A V ∧Split (pr₂ A.p V.enter)):
    Works A j t V:=by
  have b:=curves A j d
  have v:=PureUnorderedStrata.separated A j
  have c:Curves C:=⟨b.small⟩
  have w:IsSeparated (C).p.left:=v
  have e:=decidePiece A j V l f.2 f.1
  have u:IsEmpty (Point (B).Y):=⟨fun z=>isEmptyElim (Schemes.origin (show Point (PureAtlas.void U) from z))⟩
  have z:=PureUnorderedStrata.systems B V x u e
  let p:DeligneArrows.Map B C:=enlarge B t (PurePointed.old B u t)
  exact ⟨b,v,c,w,x,y,e,z,PurePointed.systems p V x y (PurePointed.into B u t a) z.2⟩

end SharpPeriods.PureLocalCurves
