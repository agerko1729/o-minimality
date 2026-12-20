module

public import PeriodPurePairLattice.Joined

@[expose] public section

/-! # Integral puncture periods and the rank of the relative Betti group -/

noncomputable section
open Set Function CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PurePairLattice
open Cycles.Chains Cycles.Transport RelativeBetti
open DeligneRelativeCup (V Reads strip)
open PureCup (Raw Integral)
open Kronecker
variable {X : TopCat.{0}} {n : ℕ} (U:Set X)

open PureCharts (SpaceOf)
open PurePunctured (Compactification)
open PureMarks (Space)
open scoped Schemes
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient
variable {Y:Schemes.Space}(D:Compactification Y){M:DeligneMarked.Mark Y}(m:M.Finite)

include D in
theorem pathConnected:PathConnectedSpace (SpaceOf Y):=by
  have:=PureIndex.pathConnected D.X
  have:=paths D.circles
  refine ⟨Nonempty.map D.points.symm inferInstance,fun x y=>?_⟩
  simpa using (PathConnectedSpace.joined (D.points x) (D.points y)).map D.points.symm.continuous

include D in
theorem joined:DeligneEndpoints.Connected (X:=SpaceOf Y) M:=by
  have:=pathConnected D
  exact fun x y=>PathConnectedSpace.joined x.val y.val

include D m in
theorem marks:Module.finrank ℂ (DeligneEndpoints.K (X:=SpaceOf Y) M)=M.ncard-1:=by
  have:=D.discrete m
  let _:=m.fintype
  simpa only [Set.fintypeCard_eq_ncard] using rank M (joined D)

include m in
theorem size:Module.finrank ℂ (PureRelative.V M)=2*PureOpen.genus D.atlas+(D.Z.card-1)+(M.ncard-1):=by
  have:=D.discrete m
  have:=RationalHodge.finite (D.full m 1)
  rw [←(D.q M).finrank_range_add_finrank_ker,LinearMap.range_eq_top.mpr (PureRelative.onto M D.points),
    finrank_top,D.open_curve.betti,show (D.q M).ker=(strip M 1).ker from PureRelative.kernel M D.points]
  exact congrArg _ (marks D m)

include m in
theorem image:D.q M '' lattice (pair M) 1=lattice (PureCup.P D.openSpace) 1:=by
  have:=D.discrete m
  exact onto (X:=SpaceOf Y) M (Y:=SpaceOf D.X) (M:=D.Z) D.points

include m in
theorem lifts (p:D.Z→ℤ):
    (∃u∈lattice (pair M) 1,∀x,D.circles.periods (D.q M u) x=(p x:ℂ)) ↔ ∑i,p i=0:=by
  have:=PureIndex.pathConnected D.X
  rw [←PureIndex.exactImage D.circles p,←image D m]
  constructor
  · rintro ⟨u,e,l⟩;exact ⟨_,⟨u,e,rfl⟩,l⟩
  rintro ⟨_,⟨u,e,rfl⟩,l⟩;exact ⟨u,e,l⟩

end SharpPeriods.PurePairLattice
end

noncomputable section
open Set Function CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PurePairLattice
open Cycles.Chains Cycles.Transport RelativeBetti
open DeligneRelativeCup (V Reads strip)
open PureCup (Raw Integral)
open Kronecker
variable {X : TopCat.{0}} {n : ℕ} (U:Set X)

open PureCharts (SpaceOf)
open PurePunctured (Compactification)
open PureMarks (Space)
open scoped Schemes
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve
variable {Y:Schemes.Space}(D:Compactification Y){M:DeligneMarked.Mark Y}(m:M.Finite)

def Conclusion:=PathConnectedSpace (SpaceOf Y)∧Module.finrank ℂ (DeligneEndpoints.K (X:=SpaceOf Y) M)=M.ncard-1 ∧
  Module.finrank ℂ (PureRelative.V M)=2*PureOpen.genus D.atlas+(D.Z.card-1)+(M.ncard-1) ∧
  D.q M '' lattice (pair M) 1=lattice (PureCup.P D.openSpace) 1 ∧
  ∀p:D.Z→ℤ,(∃u∈lattice (pair M) 1,∀x,D.circles.periods (D.q M u) x=(p x:ℂ)) ↔ ∑i,p i=0

include m in
theorem curve:Conclusion D (M:=M):=⟨pathConnected D,marks D m,size D m,image D m,lifts D m⟩

structure Claims :Prop where
  cochains:∀{X:TopCat.{0}}(U:Set X)(n:ℕ)(x:V U n),x∈lattice (pair U) n ↔ ∃f,Reads f x ∧ Integral f
  forget:∀{X:TopCat.{0}}(U:Set X)[DiscreteTopology U],strip U 1 '' lattice (pair U) 1=lattice (PureCup.P X) 1
  curves:∀{Y:Schemes.Space}(D:Compactification Y){M:DeligneMarked.Mark Y},M.Finite→Conclusion D (M:=M)

theorem verified :Claims where
  cochains U _ x:=lattice_iff U x
  forget:=@project
  curves:=@curve

end SharpPeriods.PurePairLattice
