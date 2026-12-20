module

public import PeriodLogarithmicLimit.Comparison

@[expose] public section

/-!
# Formula for specialization on the Betti fiber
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

open AlgebraicBundle.Arc (logCoord)
open RelativeBetti.Monodromy (punctured left)
variable {z : ℂ} (hz : 0<z.im)

theorem specialize (hp : p.Valid c) (s : Set (Fin m ⊕ Fin n)) :
    (BoundaryMixed.limit D C G.toGerm Q (A.sub s)).map (read D C G Y z).toLinearMap=
      Submodule.span ℂ (shifted A (point D C G z) (MarkedDisc.limiting p (w hz c) 0) '' s) := by
  let t := A.slots D.image C (G.point 0)
  obtain ⟨U,hU,a⟩ := A.observed_eq _ _ G Y t p hp
  exact comparison A D C G Y t p hU a Q hz s


end SharpPeriods.LogarithmicLimit
