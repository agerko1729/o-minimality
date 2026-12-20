module

public import PeriodPureFamilies.Complement

@[expose] public section

/-! # Identification with the true open fiber through its compactification -/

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

open RelativeBetti (pull)
namespace Empty
variable {U:Schemes.Space} (D:PurePunctured.Compactification U) {M:Set (Point U)}(e:M=∅)
include e in
theorem bij:Bijective (D.q M):=by subst M; exact PureLinkDual.bijective D

def transfer : Rel (X:=SpaceOf U) M ≃ₗ[ℂ] Open (X:=SpaceOf D.X) D.Z:=
  LinearEquiv.ofBijective _ (bij D e)

theorem steps (m:M.Finite)(p:ℤ):
    (D.degreeOne m).F p=((PureRelative.base D.open_curve).F p).comap (transfer D e).toLinearMap ∧
    (D.degreeOne m).W p=((PureRelative.base D.open_curve).W p).comap (transfer D e).toLinearMap:=by
  subst M
  exact PureLinkDual.steps D p
end Empty

namespace Complement
variable {L}(R:Complement L Q)(s:Point S)
abbrev transfer :MixedComparison.V (first Q) s≃ₗ[ℂ]Open (punctures L s):=
  Empty.transfer (R.model s) (R.noMarks s)

local notation "D" => model R s
theorem integral (v:MixedComparison.V (first Q) s)(m:v∈(first Q).lattice.carrier s):
    R.transfer s v∈lattice (PureCup.P (D).openSpace) 1 :=by
  have e:(boundary Q s).Finite:=(R.noMarks s).symm ▸ finite_empty
  exact (PurePairLattice.image (D) e).le ⟨v,m,rfl⟩

def homeo :C(SpaceOf (Schemes.fiber Q.p s),PureGerms.Part (punctures L s)ᶜ):=⟨(D).points,(D).points.continuous⟩
theorem total:DelignePairWeights.forget (X:=SpaceOf (Schemes.fiber Q.p s)) (boundary Q s) ≫
    R.removed.arrow s=PureGerms.hom (R.homeo s):=by
  apply Cycles.Transport.pair_ext
  ext w
  exact Subtype.ext (R.agrees s w).symm

theorem calculate (u:Open (punctures L s)):R.transfer s (pull 1 (R.removed.arrow s) u)=u:=by
  let t:= PureRelative.equiv (X:=SpaceOf X) (Y:=SpaceOf (Schemes.fiber Q.p s)) (M:=marks L s) (D).points
  change t.symm (pull 1 (DelignePairWeights.forget (X:=SpaceOf (Schemes.fiber Q.p s)) (boundary Q s))
    (pull 1 (R.removed.arrow s) u))=u
  erw [←BettiModel.compound (DelignePairWeights.forget (X:=SpaceOf (Schemes.fiber Q.p s)) (boundary Q s)) (R.removed.arrow s) 1 u,R.total]
  exact t.symm_apply_apply u

theorem right (u:Open (punctures L s)):pull 1 (R.removed.arrow s) u=(R.transfer s).symm u:=
  (R.transfer s).injective ((R.calculate s u).trans ((R.transfer s).apply_symm_apply u).symm)

theorem onto (h:CompactHodge.Isomorphism L):PureTravel.Onto (marked L) R.removed:=by
  refine ⟨fun s=>(compact L h s).surjective,fun s v=>⟨R.transfer s v,?_⟩⟩
  rw [R.right,LinearEquiv.symm_apply_apply]
end Complement
end SharpPeriods.PureFamilies
