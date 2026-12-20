module

public import PeriodPureFamilies.Evaluation

@[expose] public section

/-! # Duality of the canonical mixed filtrations in every fiber -/

noncomputable section
open CategoryTheory Set Function AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureFamilies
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

variable {L} (R:Complement L Q)
open DeligneSystems (travel)
open RelativeBetti (pull)
open PureLinkDual (ann)
open MixedComparison (V)

theorem reflect {H K J Y:Type}
    [AddCommGroup H][Module ℂ H][AddCommGroup K][Module ℂ K]
    [AddCommGroup J][Module ℂ J][AddCommGroup Y][Module ℂ Y]
    (a:H≃ₗ[ℂ]K)(b:K≃ₗ[ℂ]Module.Dual ℂ J)(c:J≃ₗ[ℂ]Y)(p:Submodule ℂ J):
    (ann b p).comap a.toLinearMap=ann ((a.trans b).trans c.symm.dualMap) (p.map c.toLinearMap):=by
  ext t
  change a t ∈ann b p ↔ _
  rw [PureLinkDual.test,PureLinkDual.test]
  constructor
  · rintro e _ ⟨u,k,rfl⟩
    change b (a t) (c.symm (c u))=0
    rw [c.symm_apply_apply,e _ k]
  intro e u k
  have q:=e (c u) ⟨u,k,rfl⟩
  change b (a t) (c.symm (c u))=0 at q
  rwa [c.symm_apply_apply] at q

namespace Complement
variable (h:CompactHodge.Isomorphism L)
  {z:Z2 (SpaceOf X)}(k:Oriented (periods (atlas X)) z)
local notation "D" => model R

theorem duality:Pairs (CompactHodge.family L h) R.family (R.evaluate h k):=by
  refine ⟨R.flat h k,R.integer h k,fun s p=>?_,fun s p=>?_⟩
  · have j: (boundary Q s).Finite:=(R.noMarks s).symm ▸ finite_empty
    have l:= (Empty.steps (D s) (R.noMarks s) j p).1
    have i:= (changed L h s (same L s).symm (marks L s).finite_toSet (2-p)).1
    erw [PureLinkDual.hodge (D s).algebraic (D s).circles k p] at l
    rw [←i]
    exact l.trans (reflect _ _ _ _)
  have j: (boundary Q s).Finite:=(R.noMarks s).symm ▸ finite_empty
  have l:= (Empty.steps (D s) (R.noMarks s) j p).2
  have i:= (changed L h s (same L s).symm (marks L s).finite_toSet (1-p)).2
  erw [PureLinkDual.weights (D s).algebraic (D s).circles k p] at l
  rw [←i]
  exact l.trans (reflect _ _ _ _)

def Result:=(∀s,DeligneEffective.Effective (R.family s)∧DeligneGradedPolarization.All (R.family s)) ∧
  ∃(z:Z2 (SpaceOf X))(k:Oriented (periods (atlas X)) z),Pairs (CompactHodge.family L h) R.family (R.evaluate h k)

theorem result:Result R h:=by
  obtain ⟨w,r,_⟩:=(PurePunctured.proper X).open_curve.first
  exact ⟨fun s=>⟨R.effective s,R.polarized s⟩,w,r,R.duality h r⟩
end Complement

structure Claims :Prop where
  motion:∀{X:Schemes.Space}[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}{n:ℕ}
    {L:Marking P.space (SpaceOf X) n}(R:Complement L Q)(h:CompactHodge.Isomorphism L),R.Result h

theorem verified :Claims:=⟨@Complement.result⟩
end SharpPeriods.PureFamilies
