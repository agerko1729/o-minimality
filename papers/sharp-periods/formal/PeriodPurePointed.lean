module

public import PeriodPurePointed.Endpoint

@[expose] public section

/-! # Simultaneous stratification for punctured and pointed curves -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PurePointed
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
open PureUnorderedStrata (openFamily Conclusion)
variable (A:Family K) [LocallyOfFiniteType U.hom][CompactSpace U.left](j:U⟶A.X)[IsOpenImmersion j.left]
    (t:Z⟶U)[IsClosedImmersion t.left]
local notation "B" => openFamily A j
abbrev model:=replace B t
local notation "C" => model A j t

def Joint [Curves B][IsSeparated (B).p.left][Curves C][IsSeparated (C).p.left] (P:Piece (affine K)):=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R)(hs:Smooth V.space.hom)
    (u:(B).supports V.support)(w:(C).supports V.support),
    @Site.piece _ V hs=P ∧Conclusion B V u ∧All C V w

def Stratified:=∃(_:Curves B)(_ :IsSeparated (B).p.left)(_:Curves C)(_ :IsSeparated (C).p.left)
    (D:Partition (affine K) univ),∀P∈D.pieces,Joint A j t P

theorem stratified [IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left](l:Omits j A.i)
    (d:Split A.p)(a:Single C):Stratified A j t:=by
  have b:=PureUnorderedStrata.curves A j d
  have v:=PureUnorderedStrata.separated A j
  have c:Curves C:=⟨b.small⟩
  have w:IsSeparated (C).p.left:=v
  let F:Unit→Family K:=fun _=>A
  have i (_x:Unit):IsSeparated (F _x).p.left:=inferInstanceAs (IsSeparated A.p.left)
  have s (_x:Unit):SmoothOfRelativeDimension 1 (F _x).p.left:=inferInstanceAs (SmoothOfRelativeDimension 1 A.p.left)
  obtain ⟨D,r⟩:=PureUnorderedStrata.regular F (fun _=>PureUnorderedStrata.proper A d)
    ((selectable (B).p (B).i).both (selectable (C).p (C).i))
  refine ⟨b,v,c,w,D,fun P q=>?_⟩
  obtain ⟨⟨V,m,h,rfl,f⟩,x,y⟩:=r P q
  have e:=PureUnorderedStrata.decidePiece A j V l d (f ())
  have u:IsEmpty (Point (B).Y):=⟨fun z=>isEmptyElim (Schemes.origin (show Point (PureAtlas.void U) from z))⟩
  have z:=PureUnorderedStrata.systems B V x u e
  let p:DeligneArrows.Map B C:=enlarge B t (old B u t)
  exact ⟨V,m,h,x,y,rfl,z,systems p V x y (into B u t a) z.2⟩

end SharpPeriods.PurePointed
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PurePointed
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

variable (B:Family K)
omit [Algebra.FiniteType ℂ K] in
theorem mono (a:Injective (along (B.i≫B.p))):Single B:=by
  intro x
  left
  intro y u z v
  let q:=Schemes.inclusion B.p (specMap x)
  obtain ⟨w,h⟩:=(Schemes.fiber_mem B.p (specMap x) B.i _).mp u
  obtain ⟨t,k⟩:=(Schemes.fiber_mem B.p (specMap x) B.i _).mp v
  have e:w=t:=by
    apply a
    rw [Schemes.along_comp,comp_apply,comp_apply,h,k]
    exact ((Schemes.fiber_range B.p _).le (mem_range_self y)).trans
      ((Schemes.fiber_range B.p _).le (mem_range_self z)).symm
  exact Schemes.along_inj q (h.symm.trans ((congrArg (along B.i) e).trans k))

structure Claims :Prop where
  sub:∀{S:Space}[Smooth S.hom]{P Q:Pair S}
    {M:DeligneStrata.Structure P}{N:DeligneStrata.Structure Q}{f:BoundaryProjection.Map P Q}
    (_:DeligneSubflags.Sub f M N){d l:ℕ},
    DeligneSystems.Admissible N d l→DeligneSystems.Admissible M d l
  one:∀{K:Type}[CommRing K][Algebra ℂ K](B:Family K),Injective (along (B.i≫B.p))→Single B
  curve:∀{U Z:Space}{K:Type}[CommRing K][Algebra ℂ K][Algebra.FiniteType ℂ K](A:Family K)
    [LocallyOfFiniteType U.hom][CompactSpace U.left](j:U⟶A.X)[IsOpenImmersion j.left]
    (t:Z⟶U)[IsClosedImmersion t.left][IsSeparated A.p.left][SmoothOfRelativeDimension 1 A.p.left],
    Omits j A.i→Split A.p→Single (model A j t)→Stratified A j t

theorem verified:Claims:=⟨@admissible,@mono,@stratified⟩

end SharpPeriods.PurePointed
