module

public import PeriodLogarithmicFlags

@[expose] public section

/-!
# Comparison with every ramified unipotent Deligne chart
-/

noncomputable section

namespace SharpPeriods.LogarithmicLimit

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
open LogarithmicRows
open MarkedLattice (band)
open CurveTest.DiscGerm (K O)
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ}

open BoundaryTransport (Tube)
open BoundaryLattice (Sq)
open BoundaryDisc (puncture ramify)
variable (A : Frame P m n) {d : ℤ} (D : PerversePeriods.Realization P d) (C : Chart D.image.M)
  {c : ℝ} (G : Tube C.ring c) (Y : BoundaryMixed.Solution D C G.toGerm c) (e : LogarithmicRows.Slots C.r m n)
  (p : MarkedDisc.Parts (A.values D.image C G.toGerm))
  {V : Sq ℂ C.r} (v : IsUnit V)
  (h : ∀ w : RelativeBetti.Monodromy.left c,A.observed D.image C G Y e w=step e (p.log w.val)*V)
  {b : ℕ} {hb : 0<b} (Q : BoundaryLattice.Chart (ramify Y hb) {0})


include h v
theorem residue : Q.B=(b:ℂ) • BoundaryDisc.residue 2 Y.M := by
  have t := BoundaryDisc.selected (A.square _ _ G Y e p h v)
  have u := BoundaryDisc.ramified_log Y _ hb t
  exact BoundaryLattice.unique_residue BoundaryLattice.zero_separate Q.labels
    (BoundaryLattice.nil_labels u.1) (Q.deck.trans u.2.symm)

theorem matrix : ∀ᶠ z in 𝓝[≠] (0:ℂ),
    A.matrix D.image C e (G.point (z^b)) * BoundaryDisc.frame (ramify Y hb) Q.B z=
      step e (p.regular (z^b))*V := by
  have a := BoundaryDisc.selected (A.square _ _ G Y e p h v)
  have small (q : ℝ) : ∀ᶠ z in 𝓝 (0:ℂ),‖z‖<Real.exp q :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp [Real.exp_pos])
  have tend : Tendsto (fun z : ℂ => z^b) (𝓝 0) (𝓝 0) := by
    have t : ContinuousAt (fun z:ℂ => z^b) 0 := (continuousAt_id' (0:ℂ)).pow b
    simpa only [zero_pow hb.ne'] using t.tendsto
  filter_upwards [self_mem_nhdsWithin,(small (c/b)).filter_mono nhdsWithin_le_nhds,
    (tend.eventually (small c)).filter_mono nhdsWithin_le_nhds] with z hz ht hu
  rw [residue A D C G Y e p v h Q,BoundaryDisc.ramified_frame Y _ hb a.2 ⟨hz,ht⟩]
  exact A.extend _ _ G Y e p h v ⟨pow_ne_zero _ hz,hu⟩


end SharpPeriods.LogarithmicLimit
