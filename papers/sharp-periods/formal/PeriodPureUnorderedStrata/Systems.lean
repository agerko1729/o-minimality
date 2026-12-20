module

public import PeriodPureUnorderedStrata.Intrinsic

@[expose] public section

/-! # The intrinsic variation and topological product on each stratum -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureUnorderedStrata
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
variable (A:Family K) [LocallyOfFiniteType U.hom][CompactSpace U.left](j:U⟶A.X)[IsOpenImmersion j.left]
local notation "B" => openFamily A j

omit [Algebra.FiniteType ℂ K] in
theorem separated [IsSeparated A.p.left] : IsSeparated (B).p.left:=
  inferInstanceAs (IsSeparated (j.left≫A.p.left))

theorem curves [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left](d:Split A.p):Curves B:=by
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

end SharpPeriods.PureUnorderedStrata
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureUnorderedStrata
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
open DeligneCurveBase (Curves)
open PureGraphDescent (Models Absolute)
open PureGraphCurves (Result)
variable (B:Family K)[Curves B][IsSeparated B.p.left]
  (V:Site (affine K))[Algebra.IsStandardSmooth ℂ V.R][Smooth V.space.hom](h:B.supports V.support)
local notation "C" => restrict B V.enter
def Conclusion:=(RelativeBetti.family (C).p (C).i).Trivializes ∧∀k,Result _ (M B V h k)

theorem systems (v:IsEmpty (Point B.Y))(q:IsEmpty (Point (C).X) ∨Ready (C).p):Conclusion B V h:=by
  rcases q with r|r
  · have:=r
    exact ⟨void _,fun k=>null (B.into V.enter h k) r _⟩
  have u:IsEmpty (Point (C).Y):=⟨fun z=>v.false (along (pr₁ _ _) z)⟩
  obtain ⟨b,c⟩:=r (C).i u
  refine ⟨b,fun k=>?_⟩
  let E:Models (B.into V.enter h k):=(c k).choose
  have e:M B V h k=E.M:=funext fun x=>intrinsic B V h k x (E.model x) (E.finite x)
  rw [e]
  exact (c k).all E

end SharpPeriods.PureUnorderedStrata
