module

public import PeriodPureOpenVariation.Model

@[expose] public section

/-! # Identification with any smooth projective compactification of the open fibers -/

noncomputable section
open CategoryTheory Set Function AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureOpenVariation
open PureLink PureMarks PureCup PureDisk
open PureRiemann (Oriented Z2)
open RelativeBetti (lattice)
open Cycles.Transport (pair)
open PureCharts (Algebraic SpaceOf)
open Schemes (Point)
open scoped Schemes
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient
attribute [local instance] PureCompactPair.pure PureIndex.pathConnected
variable {X:Schemes.Space} [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]

open CompactRows (first)
open CompactMotion (Marking)
open GeometricPeriods (Pair)
open DeligneStrata (Structure)
open PureTravel (Removed)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}{n:ℕ}
  (L:Marking P.space (SpaceOf X) n) (h:CompactHodge.Isomorphism L)

open PureFamilies (Complement Pairs)
open DeligneSystems (Admissible Span)
open Schemes (along)
variable {L}(R:Complement L Q)(h:CompactHodge.Isomorphism L)
attribute [local instance] PureIntrinsic.points CompactHodge.hausdorff
variable (b:Fin n→(S⟶X))(r:∀j x,L.mark j x=along (b j) x)

theorem intrinsic (s:Point S)(E:PurePunctured.Compactification (Schemes.fiber Q.p s))
    (m:(PureFamilies.Complement.boundary Q s).Finite):R.family s=E.mixed m 1:=by
  change (R.model s).degreeOne m=_
  exact E.agrees_mixed m (R.model s) 1

structure Claims :Prop where
  comparison:∀{X:Schemes.Space}[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}{n:ℕ}
    {L:Marking P.space (SpaceOf X) n}(R:Complement L Q)(h:CompactHodge.Isomorphism L)
    (b:Fin n→(S⟶X)),(∀j x,L.mark j x=along (b j) x)→Result R h
  intrinsic:∀{X:Schemes.Space}[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}{n:ℕ}
    {L:Marking P.space (SpaceOf X) n}(R:Complement L Q)(s:Point S)
    (E:PurePunctured.Compactification (Schemes.fiber Q.p s))
    (m:(PureFamilies.Complement.boundary Q s).Finite),R.family s=E.mixed m 1

theorem verified:Claims:=⟨@result,@intrinsic⟩
end SharpPeriods.PureOpenVariation
