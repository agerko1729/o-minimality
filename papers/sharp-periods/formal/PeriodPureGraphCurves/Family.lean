module

public import PeriodPureGraphCurves.Scheme

@[expose] public section

/-! # Geometric stability and comparison with the compact marked product -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphCurves
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open ProjectiveMotion (ambient base target product graph closedSet Distinct)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
open scoped Schemes
variable {S X:Space}{n:ℕ}{b:Fin n→(S⟶X)}
variable {Y:Space}

variable [Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
variable (v:Distinct b)

abbrev compactPair:=ProjectiveMotion.data b v 1
abbrev labels:CompactMotion.Marking (compactPair v).space (SpaceOf X) n:=
  ProjectiveMotion.labels (base S X) (ProjectiveMotion.inclusion b)
    (ProjectiveMotion.model b v _ (ProjectiveMotion.union b))

omit [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem iso:CompactHodge.Isomorphism (P:=compactPair v) (labels v):=
  ProjectiveMotion.first (base S X) (ProjectiveMotion.inclusion b)
    (ProjectiveMotion.model b v _ (ProjectiveMotion.union b))

omit [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem same (s:Point S):PureFamilies.punctures (P:=compactPair v) (labels v) s=missing b s:=by
  rw [PureFamilies.same,missing,zone,image_univ]
  rfl

namespace Open
variable (D:Open b Y)
abbrev G:=RelativeBetti.family D.p (PureAtlas.mark Y)

def presentation:PureGraphBundle.Presentation D.G.bundle (motion b) univ ∅:=by
  refine ⟨D.points,fun s w=>?_,fun s w _=>?_⟩
  · change along D.p w=s ↔(D.chart w).1=s
    rw [D.first]
  change w∈range (along (PureAtlas.mark Y)) ↔ (D.chart w).2∈zone (motion b) ∅ s
  rw [DeligneCech.empty,zone,image_empty]
  rfl

omit [CompactSpace S.left] in
include v in
theorem trivial:D.G.Trivializes:=
  PureGraphBundle.trivial (PureFamilies.atlas X) v _ D.presentation

include D in
omit [CompactSpace S.left][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem finite:LocallyOfFiniteType Y.hom:=by rw [←D.i.w];infer_instance
include D in
omit [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem compact:CompactSpace Y.left:=by
  have:=Strata.noetherian (ambient S X)
  exact isCompact_univ_iff.mp (D.i.left.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
    (TopologicalSpace.NoetherianSpace.isCompact _))

abbrev pair (k:ℕ):Pair S:=
  letI:=D.finite
  letI:=D.compact
  ⟨Y,PureAtlas.void Y,D.p,PureAtlas.mark Y,k,Or.inl (D.trivial v)⟩

def model:PureFamilies.Complement (P:=compactPair v) (labels v) (D.pair v 1) where
  f:=D.f
  immersion s:=D.fiberOpen s
  image s:=by rw [same];exact D.range_fiber s
  empty:=⟨fun y=>isEmptyElim (Schemes.origin (show Point (PureAtlas.void Y) from y))⟩

theorem theorem_one:PureOpenVariation.Result (D.model v) (iso v):=
  PureOpenVariation.result (D.model v) (iso v) b (fun _ _=>rfl)
end Open
end SharpPeriods.PureGraphCurves
