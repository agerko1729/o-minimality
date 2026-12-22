module

public import Speissegger.Analytic.Input
public import Speissegger.Singular
public import Speissegger.Recovery.Returns

@[expose] public section

/-!
# Analytic first returns in the square

The velocity is jointly analytic through a compact parameter set
times the closed square. The trajectory and both endpoints are in
the open square. The common expansion is fixed before the family.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.Analytic

set_option autoImplicit false

variable {A Q : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {B : Set A} {V : A × Plane → Plane} {W H : Set (A × Plane)} {p : Q → A} {D : Set (Q × Plane)}
local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Ly" => ContinuousLinearMap.snd ℝ ℝ ℝ

/-- This local statement needs no definability of the parameter set. -/
theorem covered (hB : IsCompact B)
    (h : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (U : Scene.Generic (Recovery.compactSystem B V h).Index) :
    Scalar.covered (Recovery.compactSystem B V h) U := by
  obtain ⟨y,ht,hp,hq⟩ := compact_inputs hB h U
  exact Singular.cover (compact_regular hB h U) (Terminal.State.initial U) y ht hp hq

theorem compact_coverage (hB : IsCompact B) : Recovery.CompactCoverage B :=
  fun _ h _ U => covered hB h U

theorem analytic_square_pull (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hp : DefMap sourceAtoms univ p) (hk : Definable sourceAtoms D)
    (hsub : D ⊆ (p ⁻¹' B) ×ˢ Metric.ball 0 1) :
    Definable sourceAtoms (Cone.mono (Recovery.liftField p V) D Lx) ∧
    Definable sourceAtoms (Cone.mono (Recovery.liftField p V) D Ly) :=
  Recovery.analytic_square_pull (compact_coverage hB) hB hb ha hp hk hsub

theorem analytic_marked_returns (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hsw : W ⊆ B ×ˢ Metric.ball 0 1) (hsh : Recovery.within B H)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (markedReturns V W H) :=
  Recovery.analytic_marked_returns (compact_coverage hB) hB hb ha hw hh hsw hsh hconn hd

theorem analytic_returns (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hsw : W ⊆ B ×ˢ Metric.ball 0 1) (hsh : Recovery.within B H)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (returns V W H) :=
  returns_definable_of_marks (analytic_marked_returns hB hb ha hw hh hsw hsh hconn hd)

end Speissegger.Analytic
