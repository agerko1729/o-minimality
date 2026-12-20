module

public import PeriodPureIndex.Image

@[expose] public section

/-! # Integral cohomology at the punctures of a smooth curve -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureIndex
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


open Disk (unitPeriod unitPeriod_ne_zero)
open RelativeBetti (lattice)

open scoped Schemes
open PureCharts (SpaceOf)
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve

variable (U:Schemes.Space)[PureIntrinsic.Projective U][AlgebraicGeometry.IsIntegral U.left]
  [AlgebraicGeometry.SmoothOfRelativeDimension 1 U.hom]

theorem pathConnected:PathConnectedSpace (SpaceOf U):=by
  obtain ⟨g,_,r⟩:=PureIntrinsic.curve U
  apply connected
  exact (DeligneCech.backward (PureIntrinsic.map U) (DeligneCech.empty (PureIntrinsic.mark U)) 0).finrank_eq.trans (r.numbers.rank 0)

def Conclusion (A:Atlas X)(M:Finset X)(S:System A M):=
  Injective (res M) ∧ (∀v,res M v∈lattice (P (Space M)) 1 ↔v∈lattice (P X) 1) ∧
  S.periods.ker=(res M).range ∧
  (∀v∈lattice (P (Space M)) 1,∀i,IntVal (S.periods v i)) ∧
  ∀d:M→ℤ,(∃v∈lattice (P (Space M)) 1,∀i,S.periods v i=(d i:ℂ)) ↔ ∑i,d i=0

theorem meridians [T2Space X][CompactSpace X][PreconnectedSpace X](S:System A M):Conclusion A M S:=
  ⟨S.injection,S.lattice,S.kernel,fun _ h=>S.integers h,exactImage S⟩

structure Claims :Prop where
  compact :∀{X:TopCat.{0}}[T2Space X][CompactSpace X][PreconnectedSpace X]
    (A:Atlas X)(M:Finset X)(S:System A M),Conclusion A M S
  projective :∀(U:Schemes.Space)[PureIntrinsic.Projective U][AlgebraicGeometry.IsIntegral U.left]
    [AlgebraicGeometry.SmoothOfRelativeDimension 1 U.hom],PathConnectedSpace (SpaceOf U) ∧
    ∀(A:Atlas (SpaceOf U))(M:Finset (SpaceOf U))(S:System A M),Conclusion A M S

theorem verified :Claims where
  compact _ _ S:=meridians S
  projective U _ _ _:=by
    have:=pathConnected U
    exact ⟨this,fun _ _ S=>meridians S⟩

end SharpPeriods.PureIndex
