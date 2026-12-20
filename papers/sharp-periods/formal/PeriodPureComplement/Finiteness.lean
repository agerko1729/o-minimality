module

public import PeriodPureComplement.Scheme

@[expose] public section

/-! # Finiteness of integral homology on the open scheme -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureComplement
open PureCharts (SpaceOf)
open Schemes
open scoped Schemes
variable {X:Space} [LocallyOfFiniteType X.hom] (M:Finset (Point X))

open RelativeBetti.IntegralChains

variable [QuasiCompact X.hom]

theorem finiteness : FiniteType (PureMarks.Space (X:=SpaceOf X) M):=
  (finite_scheme (scheme M)).homeo (points M)

theorem betti (n:ℕ):Module.Finite ℤ (RelativeBetti.HZ (PureCup.P (PureMarks.Space (X:=SpaceOf X) M)) n):=by
  let U:=PureMarks.Space (X:=SpaceOf X) M
  refine finite_pair (PureCup.P U) (finiteness M) ?_ n
  have := compact M
  have := of_closed (PureAtlas.mark (scheme M))
  have := RelativeBetti.IntegralChains.compact (PureAtlas.mark (scheme M))
  have : IsEmpty (Point (PureAtlas.void (scheme M))) := ⟨fun x=>isEmptyElim (origin x)⟩
  exact (finite_scheme (PureAtlas.void (scheme M))).homeo (Homeomorph.empty (Y:=↥(∅:Set U)))

end SharpPeriods.PureComplement
