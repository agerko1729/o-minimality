module

public import PeriodPureFamilies.Transfer

@[expose] public section

/-! # A perfect integral-valued pairing invariant under path transport -/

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

abbrev Dual (P Q:Pair S):=∀s:Point S,MixedComparison.V Q s≃ₗ[ℂ]Module.Dual ℂ (MixedComparison.V P s)
structure Pairs {P Q:Pair S}(M:Structure P)(N:Structure Q)(e:Dual P Q):Prop where
  flat:∀{x y:Point S}(γ:Path x y)(u:MixedComparison.V Q x)(v:MixedComparison.V P x),
    e y (travel γ u) (travel γ v)=e x u v
  integral:∀s u,u∈Q.lattice.carrier s →∀v,v∈P.lattice.carrier s→e s u v∈RationalHodge.ZC
  hodge:∀s p,(N s).F p=ann (e s) ((M s).F (2-p))
  weights:∀s p,(N s).W p=ann (e s) ((M s).W (1-p))

abbrev atlas (X:Schemes.Space)[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]:=
  (PurePunctured.proper X).atlas

namespace Complement
variable (h:CompactHodge.Isomorphism L)
  {z:Z2 (SpaceOf X)}(k:Oriented (periods (atlas X)) z)
local notation "D" => model R

def evaluate:Dual (first P) (first Q):=fun s=>
  ((R.transfer s).trans (PureLinkDual.equivalence (D s).algebraic (D s).circles k)).trans
    ((compact L h s).symm.dualMap)

include R in
theorem link (s:Point S):Pairing (punctures L s):=curve (D s).circles

theorem value (s:Point S)(v:MixedComparison.V (first Q) s)(u:MixedComparison.V (first P) s):
    R.evaluate h k s v u=PureRiemann.eval z ((R.link s).cup ((compact L h s).symm u) (R.transfer s v)):=rfl

theorem integer (s:Point S)(v:MixedComparison.V (first Q) s)(m:v∈(first Q).lattice.carrier s)
    (u:MixedComparison.V (first P) s)(n:u∈(first P).lattice.carrier s):
    R.evaluate h k s v u∈RationalHodge.ZC:=by
  apply PureLinkDual.integer (D s).algebraic (D s).circles k (R.transfer s v) ((compact L h s).symm u) (R.integral s v m)
  apply (compact_integral L h s _).mp
  rwa [LinearEquiv.apply_symm_apply]

theorem computes:PureTravel.Computes (marked L) R.removed R.link (fun s u v=>R.evaluate h k s v u) (PureRiemann.eval z):=by
  intro s u v
  change R.evaluate h k s (pull 1 (R.removed.arrow s) v) (compact L h s u)=_
  rw [value,LinearEquiv.symm_apply_apply,R.calculate]

theorem flat {x y:Point S}(γ:Path x y)(v:MixedComparison.V (first Q) x)(u:MixedComparison.V (first P) x):
    R.evaluate h k y (travel γ v) (travel γ u)=R.evaluate h k x v u:=by
  have e:PureMoving.Local (punctures L):=by
    rw [show punctures L=L.marked from funext (same L)]
    exact PureMoving.local_ (atlas X) L.mark L.distinct
  exact PureTravel.along_path (marked L) R.removed R.link P.stable Q.stable (fun s u v=>R.evaluate h k s v u)
    (PureRiemann.eval z) (R.computes h k) (R.onto h) e γ u v

end Complement
end SharpPeriods.PureFamilies
