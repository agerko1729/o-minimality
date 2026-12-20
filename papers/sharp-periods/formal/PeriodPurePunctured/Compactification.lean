module

public import PeriodPureRelative
public import PeriodPureAnalytic
public import PeriodDeligneMarked

@[expose] public section

/-! # Compactification of a smooth open algebraic curve -/

noncomputable section
open CategoryTheory AlgebraicGeometry Function Set
open scoped Classical Topology
namespace SharpPeriods.PurePunctured
open Schemes
open PureCharts (SpaceOf Algebraic)
open DeligneMarked (Mark)
open DeligneGeometry
open scoped Schemes
variable {X U:Space}

structure Compactification (U:Space) where
  X:Space
  [projective:PureIntrinsic.Projective X]
  [integral:AlgebraicGeometry.IsIntegral X.left]
  [smooth:SmoothOfRelativeDimension 1 X.hom]
  i:U⟶X
  [openImmersion:IsOpenImmersion i.left]
  Z:Finset (Point X)
  image:range (along i)=PureMarks.W (X:=SpaceOf X) Z

attribute [instance] Compactification.projective Compactification.integral Compactification.smooth Compactification.openImmersion

variable [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]

def proper (X:Space)[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom]:Compactification X:=
  ⟨X,𝟙 _,∅,by
    ext x
    constructor
    · intro _;simp [PureMarks.W]
    intro _;exact ⟨x,Category.comp_id x⟩⟩

omit [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] in
theorem finite (X:Space)[PureIntrinsic.Projective X]:LocallyOfFiniteType X.hom:=by
  have:IsProper X.hom:=PureIntrinsic.proper X
  infer_instance

attribute [local instance] finite
def complement (Z:Finset (Point X)):Compactification (PureComplement.scheme Z):=
  ⟨X,PureComplement.inclusion Z,Z,PureComplement.image Z⟩

namespace Compactification
variable (D:Compactification U)
abbrev openSpace:=PureMarks.Space (X:=SpaceOf D.X) D.Z
def points:Point U ≃ₜ D.openSpace:=
  (along_embedding D.i).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr D.image)
theorem agrees (x:Point U):(D.points x).val=along D.i x:=rfl

include D in
theorem finite :LocallyOfFiniteType U.hom:=by
  rw [←D.i.w]
  have:=SmoothOfRelativeDimension.smooth 1 D.X.hom
  infer_instance

include D in
theorem compact:CompactSpace U.left:=by
  have:IsProper D.X.hom:=PureIntrinsic.proper D.X
  have:=Strata.noetherian D.X
  exact isCompact_univ_iff.mp (D.i.left.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
    (TopologicalSpace.NoetherianSpace.isCompact _))

include D in
theorem hausdorff:T2Space (SpaceOf U):=by
  have:T2Space (Point D.X):=PureOpen.separated_curve D.X
  exact (along_embedding D.i).isEmbedding.t2Space

include D in
theorem discrete {M:Mark U}(m:M.Finite):DiscreteTopology M:=by
  have:=D.hausdorff
  have:=m.to_subtype
  infer_instance

include D in
theorem moduleFinite {M:Mark U}(m:M.Finite)(k:ℕ):Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k):=by
  have:=D.finite
  have:=D.compact
  obtain ⟨T⟩:=DeligneMarked.presents m
  rw [←T.real]
  exact RelativeBetti.IntegralChains.finite_closed T.i k

end Compactification
end SharpPeriods.PurePunctured
