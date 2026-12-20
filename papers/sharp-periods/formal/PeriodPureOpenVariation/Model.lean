module

public import PeriodPureDualBoundary
public import PeriodPureAll

@[expose] public section

/-! # Admissibility in arbitrary genus for a fixed curve with moving punctures -/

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

variable {z:Z2 (SpaceOf X)}(k:Oriented (periods (PureFamilies.atlas X)) z)

include r in
theorem model:PureDualRows.Model (CompactHodge.family L h) R.family (R.evaluate h k)
    (CompactRows.motion L b) (CompactHodge.col L h):=by
  have:IsProper X.hom:=PureIntrinsic.proper X
  refine ⟨R.duality h k,CompactHodge.model L h b r,fun i=>?_,CompactHodge.free L h⟩
  let v:=CompactHodge.basis X i
  have g:CompactHodge.col L h i=(fun x=>L.period x (CompactHodge.cocycle X v) (CompactHodge.closed X v)):=
    funext fun x=>CompactHodge.period L h x v
  rw [g]
  exact CompactRows.follows L b r _ _ (CompactHodge.analytic X v)

structure Result:Prop where
  dual:R.Result h
  compact:Admissible (CompactHodge.family L h) 0 2
  ordinary:PureDualBoundary.Result R.family
  logarithmic:Admissible R.family 1 2
  intervals:∀a s,Admissible R.family a s ↔Span R.family a s
  constant:∀j:Fin 2,ConstantGrades.Loops R.family 1 j∧ConstantGrades.Paths R.family 1 j

include r in
theorem result:Result R h:=by
  have:IsProper X.hom:=PureIntrinsic.proper X
  have:=SmoothOfRelativeDimension.smooth 1 X.hom
  have a:=R.result h
  obtain ⟨z,k,_⟩:=a.2
  have l:=model R h b r k
  have s:=PureDualBoundary.result l
  have g:Admissible R.family 1 2:=s.interval ((PureDualFlags.result l).2.2
    (CompactHodge.loops L h) (CompactHodge.paths L h 1) R.polarized)
  obtain ⟨_,_,p⟩:=CompactHodge.curve L h b r
  refine ⟨a,p,s,g,?_,fun i=>⟨PureDualFlags.loops l (CompactHodge.loops L h) i,
    PureDualFlags.paths l (CompactHodge.paths L h 1) i⟩⟩
  exact fun _ _=>SaitoPolarizations.verified.boundary g

end SharpPeriods.PureOpenVariation
