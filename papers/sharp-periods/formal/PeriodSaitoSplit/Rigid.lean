module

public import PeriodSaitoSplit.Sections

@[expose] public section

/-!
# A single horizontal retraction follows from the rational splittings on the fibers
-/

noncomputable section

namespace SharpPeriods.SaitoSplit

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods
open BoundaryTransport (Tube H W loop)
open BoundaryMixed (weights limit Solution)
open Hodge (Vec)
open MixedComparison (V)
open KashiwaraDisc (point)
open RelativeBetti.Monodromy (upper)
open WeightRetractions (Bundle Preserves Retracts)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)

open BoundaryTransport (flatSpace)
open RationalHodge (Agrees)
local notation "ξ" => point D C G Y
local notation "E" => H D C G Y
local notation "L" => W D C G Y T Q
abbrev Rational (w : ℂ) := (E w) ⁻¹' P.lattice.carrier (ξ w)
abbrev Flag (w : ℂ) (p : ℤ) := F D C G Y (T.G p) w

theorem full (w : ℂ) : Hodge.Full (Rational D C G Y w) := by
  obtain ⟨n,A,j⟩ := P.lattice.full (ξ w)
  refine ⟨n,A.trans (E w).symm,?_⟩
  ext v
  change E w v∈P.lattice.carrier _ ↔ ∃u,(E w).symm (A (Hodge.intVector u))=v
  rw [j]
  exact exists_congr fun _ => (E w).symm_apply_eq.symm

theorem lattice {w : ℂ} (hz : 0<z.im) (hw : 0<w.im) :
    Agrees (E w) (Rational D C G Y z) (P.lattice.carrier (ξ w)) := by
  have t := (D.image.identify.cover_flat (BoundaryTransport.pull D C G Y)).parallel
    (fun y j => HodgeComparison.curve_continuous ((BoundaryTransport.pull D C G Y).analytic y j)) P.lattice.parallel
  exact fun y => ((SchmidGeometric.flat D C G Y).same t hz hw y).symm

variable (i : Fin (l+1))
abbrev Fiber (x : Schemes.Point S) := Preserves (P.lattice.carrier x) (fun p => T.G p x) (weights T x i)
def Split := ∀x,∃! f,Fiber T i x f
abbrev Lift (w : ℂ) := Preserves (Rational D C G Y Complex.I) (Flag T D C G Y w) (L i)

include h in
theorem horizontal (s : Split T i) : ∃! f,∀w:Ω,Lift T D C G Y Q i w f := by
  apply WeightRetractions.verified.horizontal (full D C G Y Complex.I)
  · intro w
    exact WeightRetractions.identify (E w) (lattice D C G Y (by simp) w.prop)
      (BoundaryTransport.fibers D C G Y T h Q w.prop i) (fun _ _ => Iff.rfl) (s _)
  exact fun p => bundle D C G Y (T.G p) (h.filtered.step p)


end SharpPeriods.SaitoSplit
