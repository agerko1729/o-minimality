module

public import PeriodSchmidGeometric.Tests

@[expose] public section

/-!
# Betti conjugation is constant in the horizontal frame
-/

noncomputable section

namespace SharpPeriods.SchmidGeometric

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)


open MixedStrictness (starV)
open KashiwaraDisc (point)
def bar (z : ℂ) : RationalHodge.Anti (Vec C.r) (Vec C.r) :=
  (H D C G Y z).symm.toLinearMap.comp ((starV P _).comp (H D C G Y z).toLinearMap)

theorem reference (z : ℂ) (v : Vec C.r) :
    H D C G Y z (bar D C G Y z v)=starV P _ (H D C G Y z v) :=
  (H D C G Y z).apply_symm_apply _

theorem invol (z : ℂ) : Involutive (bar D C G Y z) := by
  intro v
  apply (H D C G Y z).injective
  rw [reference,reference]
  exact RationalHodge.involution _ _

theorem constant {w : ℂ} (hz : 0<z.im) (hw : 0<w.im) (v : Vec C.r) :
    H D C G Y w (bar D C G Y z v)=starV P _ (H D C G Y w v) := by
  let E := (H D C G Y z).symm.trans (H D C G Y w)
  have eqn (x) : E (H D C G Y z x)=H D C G Y w x := by simp [E]
  have t := (D.image.identify.cover_flat (BoundaryTransport.pull D C G Y)).parallel
    (fun y h => HodgeComparison.curve_continuous ((BoundaryTransport.pull D C G Y).analytic y h)) P.lattice.parallel
  have s : MapsTo E (P.lattice.carrier (point D C G Y z)) (RationalHodge.fractions (P.lattice.carrier (point D C G Y w))) := by
    intro x u
    obtain ⟨y,rfl⟩ := (H D C G Y z).surjective x
    rw [eqn]
    exact RationalHodge.integral _ (((flat D C G Y).same t hz hw y).mp u)
  have a := RationalHodge.natural (P.lattice.full _) (P.lattice.full _) E.toLinearMap s (H D C G Y z v)
  change starV P _ (E (H D C G Y z v))=E (starV P _ (H D C G Y z v)) at a
  rw [← reference,eqn,eqn] at a
  exact a.symm

include h in
theorem real_weight (hz : 0<z.im) (i : Fin (l+1)) {v : Vec C.r} (u : v∈W D C G Y T Q i) :
    bar D C G Y z v∈W D C G Y T Q i := by
  have t := BoundaryTransport.fibers D C G Y T h Q hz i
  apply (t _).mp
  rw [reference]
  have j := RationalHodge.defined T.rational (point D C G Y z) i
  have f := RationalHodge.restricts (P.lattice.full _) _ j ⟨_,(t v).mpr u⟩
  change _∈T.W i _
  exact f.symm ▸ Subtype.property _


end SharpPeriods.SchmidGeometric
