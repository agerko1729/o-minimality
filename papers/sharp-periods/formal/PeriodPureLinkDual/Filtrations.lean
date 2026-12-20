module

public import PeriodPureLinkDual.Perfect

@[expose] public section

/-! # Opposite weight and Hodge steps under cup duality -/

noncomputable section
open CategoryTheory Set Function AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureLinkDual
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
  {A:Atlas (SpaceOf X)}(a:Algebraic A){M:Finset (Point X)}(S:System A M)
  {z:Z2 (SpaceOf X)}(h:Oriented (periods A) z)

local notation "d" => (M:Set (SpaceOf X))
local notation "K" => DeligneMarked.mixed (X:=X) (M:=d) (Finset.finite_toSet M) 1

theorem compactFinite (M:Finset (Point X)):Module.Finite ℂ (Rel (X:=SpaceOf X) M):=
  RationalHodge.finite (DeligneMarked.mixed (X:=X) M.finite_toSet 1).full
omit [AlgebraicGeometry.IsIntegral X.left] in
theorem openFinite (M:Finset (Point X)):Module.Finite ℤ (RelativeBetti.HZ (P (Space (X:=SpaceOf X) M)) 1):=
  PureComplement.finite_curve M 1
attribute [local instance] compactFinite openFinite

def equivalence:Open d≃ₗ[ℂ]Module.Dual ℂ (Rel d):=dual S h (PureOpen.open_curve a S)
local notation "e" => equivalence a S h

include a in
set_option maxHeartbeats 800000 in
theorem compactRank (M:Finset (Point X)):Module.finrank ℂ ((DeligneMarked.mixed (X:=X) M.finite_toSet 1).F 1)=PureOpen.genus A:=by
  have l:= (CompactHodge.lift X (U:=(M:Set (Point X))) M.finite_toSet).finrank_eq
  change Module.finrank ℂ ((DelignePureAbsolute.absolute X 1).F 1)=_ at l
  obtain ⟨_,r,_⟩:=PureIntrinsic.curve X
  rw [show (DelignePureAbsolute.absolute X 1).F=DeligneCech.F (PureIntrinsic.map X) (DeligneCech.empty (PureIntrinsic.mark X)) 1
    from DelignePureAbsolute.step X ∅ (DeligneCech.empty (PureIntrinsic.mark X)) finite_empty 1,r.2.1 A a] at l
  exact l.symm

theorem first:PureLogarithm.flag A M=ann e ((K).F 1):=by
  let r:PureOpen.Result S:=PureOpen.open_curve a S
  apply identify
  · rw [r.forms,compactRank a M,←equalRank S h r]
    change _=Module.finrank ℂ (H (X:=SpaceOf X) M)
    rw [r.betti];omega
  intro v hv u hu
  obtain ⟨f,t,k⟩:=CompactHodge.presented X (DeligneMarked.present M.finite_toSet) u hu
  have:=SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨_,x,y⟩:=hv
  change PureRiemann.eval z ((curve S).cup u v)=0
  rw [PureLinkHodge.isotropic S t (PureCompactPair.analytic A a k) x y,map_zero]

theorem middle:(res (X:=SpaceOf X) M).range=ann e ((K).W 0):=by
  rw [(CompactHodge.weights X M.finite_toSet).1]
  exact kernel S h (PureOpen.open_curve a S)

end SharpPeriods.PureLinkDual
end

noncomputable section
open CategoryTheory Set Function AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureLinkDual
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
  {A:Atlas (SpaceOf X)}(a:Algebraic A){M:Finset (Point X)}(S:System A M)
  {z:Z2 (SpaceOf X)}(h:Oriented (periods A) z)

local notation "d" => (M:Set (SpaceOf X))
local notation "K" => DeligneMarked.mixed (X:=X) (M:=d) (Finset.finite_toSet M) 1

attribute [local instance] compactFinite openFinite
local notation "e" => equivalence a S h
local notation "r" => PureOpen.open_curve a S
local notation "H" => PureRelative.base r

theorem weights (j:ℤ):(H).W j=ann e ((K).W (1-j)):=by
  rcases lt_trichotomy j 1 with p|rfl|p
  · have u:(H).W j=⊥:=bot_unique (((H).up (show j≤0 by omega)).trans (PureRelative.start r).le)
    have v:(K).W (1-j)=⊤:=top_unique ((CompactHodge.weights X M.finite_toSet).2.ge.trans ((K).up (by omega)))
    rw [u,v,ann_top]
  · rw [PureRelative.middle r,sub_self,middle a S h]
  have u:(H).W j=⊤:=top_unique ((PureRelative.last r).ge.trans ((H).up (by omega)))
  have v:(K).W (1-j)=⊥:=(DeligneExceptional.marked_effective _ _).low _ (by omega)
  rw [u,v,ann_bot]

theorem hodge (j:ℤ):(H).F j=ann e ((K).F (2-j)):=by
  rcases lt_trichotomy j 1 with p|rfl|p
  · have u:(H).F j=⊤:=top_unique ((H).down (show j≤0 by omega))
    have v:(K).F (2-j)=⊥:=bot_unique (((K).down (show 2≤2-j by omega)).trans (PureCompactPair.upper _ _ (by omega)).le)
    rw [u,v,ann_bot]
  · exact first a S h
  have u:(H).F j=⊥:=bot_unique ((H).down (show 2≤j by omega))
  have v:(K).F (2-j)=⊤:=top_unique ((DeligneExceptional.marked_effective _ _).zero.ge.trans ((K).down (by omega)))
  rw [u,v,ann_top]

theorem integer (v:Open d)(u:Rel d)(p:v∈lattice (P (Space (X:=SpaceOf X) M)) 1)
    (q:u∈lattice (pair d) 1):e v u∈RationalHodge.ZC:=PureLinkIntegral.pairs S q p z

end SharpPeriods.PureLinkDual
