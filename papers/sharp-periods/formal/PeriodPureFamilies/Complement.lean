module

public import PeriodPureTravel
public import PeriodPureLinkDual
public import PeriodCompactHodge

@[expose] public section

/-! # An open algebraic companion to a moving marked curve -/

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

open Schemes (along fiber inclusion)
attribute [local instance] CompactHodge.hausdorff
abbrev marks (s:Point S):Finset (Point X):=(L.finite s).toFinset
abbrev punctures (s:Point S):Set (SpaceOf X):=marks L s

omit [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem same (s:Point S):punctures L s=L.marked s:=(L.finite s).coe_toFinset

def marked :PureTravel.Marked P.space (punctures L):=
  ⟨L.coord,fun s z p t=>(same L s).symm ▸ L.boundary s z p t⟩

structure Complement (Q:Pair S) where
  f:Q.X⟶X
  immersion:∀s,IsOpenImmersion (inclusion Q.p s ≫ f).left
  image:∀s,range (along (inclusion Q.p s ≫f))= (punctures L s)ᶜ
  empty:IsEmpty (Point Q.Y)

variable {L} (R:Complement L Q)
namespace Complement
def model (s:Point S):PurePunctured.Compactification (fiber Q.p s):=
  letI:=R.immersion s
  ⟨X,inclusion Q.p s ≫R.f,marks L s,R.image s⟩

abbrev boundary (Q:Pair S)(s:Point S):Set (Point (fiber Q.p s)):=range (along (Schemes.fiberMap Q.p s Q.i))

include R in
omit [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem noMarks (s:Point S):boundary Q s=∅:=by
  have:=R.empty
  exact eq_empty_iff_forall_notMem.mpr fun _ ⟨z,_⟩=>isEmptyElim (along (inclusion (Q.i ≫ Q.p) s) z)

theorem agrees (s:Point S)(w:Point (fiber Q.p s)):((R.model s).points w).val=along R.f (Schemes.fiberHomeo Q.p s w).val:=by
  change w ≫ _ ≫ R.f=(w ≫ _) ≫ R.f
  exact (Category.assoc _ _ _).symm

def removed:Removed Q.space (punctures L) where
  coord:=⟨along R.f,Schemes.continuous_along R.f⟩
  avoids s z t:=by
    obtain ⟨w,k⟩:=(Schemes.fiberHomeo Q.p s).surjective ⟨z,t⟩
    have l:=((R.model s).points w).prop
    rwa [R.agrees,k] at l
  empty _ _ _ p:=by
    have:=R.empty
    exact isEmptyElim p.choose

def family: Structure (first Q):=fun s=>(R.model s).degreeOne (M:=boundary Q s) ((R.noMarks s).symm ▸ finite_empty)

theorem effective (s:Point S):DeligneEffective.Effective (R.family s):=(R.model s).ready _
theorem polarized (s:Point S):DeligneGradedPolarization.All (R.family s):=(R.model s).polarized _

end Complement
end SharpPeriods.PureFamilies
end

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

variable (s:Point S)
open RelativeBetti (pull integral)
open DeligneExcision (dual)
variable {M:Set (Point X)}(e:L.marked s=M)

def arrow : P.space.pair s⟶pair M:=(P.space.iso s).hom ≫
  DeligneExcision.move ⟨fun w=>L.coord w.val,L.coord.continuous.comp continuous_subtype_val⟩
    (fun w t=>e ▸ L.boundary s _ w.prop t)

include h in
omit [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem isomorphism :IsIso ((integral 1).map (arrow L s e)):=by subst M;exact h s

def change := dual (arrow L s e) 1 (isomorphism L h s e)

theorem changed (m:M.Finite)(p:ℤ):
    ((DeligneMarked.mixed m 1).F p).map (change L h s e).toLinearMap=(CompactHodge.family L h s).F p ∧
    ((DeligneMarked.mixed m 1).W p).map (change L h s e).toLinearMap=(CompactHodge.family L h s).W p:=by
  subst M
  exact CompactHodge.steps L h s _ (CompactHodge.intrinsic L h) p

abbrev compact : Rel (punctures L s)≃ₗ[ℂ]MixedComparison.V (first P) s:=change L h s (same L s).symm

omit [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem calculate (u:Rel (punctures L s)):compact L h s u=pull 1 ((marked L).arrow s) u:=rfl

omit [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem compact_integral (u:Rel (punctures L s)):compact L h s u∈(first P).lattice.carrier s ↔
    u∈lattice (pair (punctures L s)) 1:=DeligneExcision.exact_lattice _ _ (isomorphism L h s (same L s).symm) u

end SharpPeriods.PureFamilies
