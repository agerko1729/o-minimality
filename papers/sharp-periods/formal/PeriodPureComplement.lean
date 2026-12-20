module

public import PeriodPureComplement.Pullback

@[expose] public section

/-! # Cohomology of the punctured complex scheme -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureComplement
open PureCharts (SpaceOf)
open Schemes
open scoped Schemes
variable {X:Space} [LocallyOfFiniteType X.hom] (M:Finset (Point X))

open PureCup
abbrev U:=PureMarks.Space (X:=SpaceOf X) M

omit [LocallyOfFiniteType X.hom] in
theorem finite_curve [PureIntrinsic.Projective X] [SmoothOfRelativeDimension 1 X.hom] (k:ℕ):
    Module.Finite ℤ (RelativeBetti.HZ (P (U M)) k):=by
  have:IsProper X.hom:=PureIntrinsic.proper X
  exact betti M k

def Conclusion :=
  (∀x,(points M x).val=along (inclusion M) x) ∧
  (∀k,Module.Finite ℤ (RelativeBetti.HZ (P (U M)) k)) ∧
  (∀k u,transfer M k u∈RelativeBetti.lattice (P (SpaceOf (scheme M))) k ↔
    u∈RelativeBetti.lattice (P (U M)) k) ∧
  ∀u,transfer M 1 (conjugation (U M) 1 u)=conjugation (SpaceOf (scheme M)) 1 (transfer M 1 u)

theorem comparison [QuasiCompact X.hom]:Conclusion M:=
  ⟨appears M,betti M,integral (U:=SpaceOf (scheme M)) (T:=U M) (points M),
    PureGerms.real (X:=U M) (Y:=SpaceOf (scheme M)) (points M)⟩

structure Claims :Prop where
  schemes :∀{X:Space} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (M:Finset (Point X)),Conclusion M

theorem verified :Claims where
  schemes M:=comparison M

end SharpPeriods.PureComplement
