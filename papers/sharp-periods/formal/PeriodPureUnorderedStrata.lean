module

public import PeriodPureUnorderedStrata.Systems

@[expose] public section

/-! # Smooth strata for arbitrary removals from an isotrivial curve -/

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

def Piecewise [Curves B][IsSeparated (B).p.left] (P:Piece (affine K)):=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom)
    (u:(B).supports V.support),@Site.piece _ V hs=P ∧ Decision A j V ∧
    Conclusion B V u

def Stratified:=∃ (_:Curves B)(_ :IsSeparated (B).p.left)(D:Partition (affine K) univ),
    ∀P∈D.pieces,Piecewise A j P

theorem stratified [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left](l:Omits j A.i)
    (d:Split A.p):Stratified A j:=by
  have:=curves A j d
  have:=separated A j
  let F:Unit→Family K:=fun _=>A
  have i (_x:Unit):IsSeparated (F _x).p.left:=inferInstanceAs (IsSeparated A.p.left)
  have s (_x:Unit):SmoothOfRelativeDimension 1 (F _x).p.left:=inferInstanceAs (SmoothOfRelativeDimension 1 A.p.left)
  obtain ⟨D,r⟩:=regular F (fun _ =>proper A d) (H:=(B).supports) (selectable (B).p (B).i)
  refine ⟨inferInstance,inferInstance,D,fun T t=>?_⟩
  obtain ⟨⟨V,m,h,rfl,a⟩,q⟩:=r T t
  have e:=decidePiece A j V l d (a ())
  have w:IsEmpty (Point (B).Y):=⟨fun z=>isEmptyElim (Schemes.origin (show Point (PureAtlas.void U) from z))⟩
  exact ⟨V,m,h,q,rfl,e,systems B V q w e⟩

theorem complement [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left](d:Split A.p):
    Stratified A (PureUnordered.inclusion A.i):=stratified _ _ (PureUnordered.removed A.i) d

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
open ProjectiveMotion (ambient base)
attribute [local instance] ProjectiveMotion.finite ProjectiveMotion.compact
variable [IsProper X.hom] (i:Z⟶ambient (affine K) X)[IsClosedImmersion i.left]
abbrev product:Family K:=⟨_,Z,base (affine K) X,i⟩
variable [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
theorem collisions:Stratified (product i) (PureUnordered.inclusion i):=by
  let A:=product i
  have:IsSeparated A.p.left:=inferInstanceAs (IsSeparated (Limits.pullback.fst (affine K).hom X.hom))
  have:SmoothOfRelativeDimension 1 A.p.left:=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst (affine K).hom X.hom))
  have d:IsotrivialCurves.Fixed A.p:=⟨X,DeligneSmoothCompletion.projective,inferInstance,inferInstance,
     ⟨Iso.refl _,Category.id_comp _⟩⟩
  exact complement A (PureUnordered.fixed d)

structure Claims :Prop where
  any:∀{U:Space}{K:Type}[CommRing K][Algebra ℂ K][Algebra.FiniteType ℂ K](A:Family K)
    [LocallyOfFiniteType U.hom][CompactSpace U.left](j:U⟶A.X)[IsOpenImmersion j.left]
    [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left],Omits j A.i→Split A.p→Stratified A j
  product:∀{X Z:Space}{K:Type}[CommRing K][Algebra ℂ K][Algebra.FiniteType ℂ K][IsProper X.hom]
    (i:Z⟶ambient (affine K) X)[IsClosedImmersion i.left]
    [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom],
      Stratified (product i) (PureUnordered.inclusion i)

theorem verified:Claims:=⟨@stratified,@collisions⟩

end SharpPeriods.PureUnorderedStrata
