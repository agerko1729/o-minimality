module

public import PeriodSchmidFrames.Theorem
public import PeriodKashiwaraRank.Theorem

@[expose] public section

/-!
# The moving weight quotients of a geometric variation on a power cover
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


abbrev algebraic := MixedFlags.moduleFlags T D h
abbrev variation := (algebraic T D h).graded.polarized.system.variation
  (fun _ _ t => HodgeComparison.curve_continuous t)
abbrev flat := D.image.identify.cover (BoundaryTransport.pull D C G Y)
abbrev cover (he : 0<e) := SchmidFrames.ramify (flat D C G Y) he

theorem weight_eq (x : Schemes.Point S) (j : Fin (l+1)) :
    ((variation T D h).fibre x).W j=T.W j x :=
  congrArg (fun B : MixedComparison.Flags P l => B.W x j) (MixedFlags.agreement T D h)

theorem flag_eq (x : Schemes.Point S) (p : ℤ) :
    MixedStrictness.F D.image (algebraic T D h).steps x p=T.G p x :=
  congrArg (fun B : MixedComparison.Flags P l => B.G x p) (MixedFlags.agreement T D h)

theorem curve (he : 0<e) (z : ℂ) (hz : z∈Hodge.upper) : HodgeComparison.Curve (cover D C G Y he).p z := by
  let f := fun t : Vec 1 => Arc.logCoord c ((e:ℂ)*t 0)
  have p : AnalyticAt ℂ f (fun _ => z) := by
    unfold f Arc.logCoord
    exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _)))
  exact BoundaryTransport.probe C G p (Arc.left (SchmidFrames.scale hz he))

variable (i : Fin l)
abbrev low := W D C G Y T Q i.castSucc
abbrev high := W D C G Y T Q i.succ
abbrev Frame (r : ℕ) := SchmidCoordinates.Frame (low T D C G Y Q i) (high T D C G Y Q i) r

theorem moving : SchmidFrames.Moving (cover D C G Y he) (variation T D h) i
    (L := low T D C G Y Q i) (U := high T D C G Y Q i) := by
  have b (z : ℂ) (t : z∈Hodge.upper) (j : Fin (l+1)) (v : Vec C.r) :
      v∈W D C G Y T Q j ↔ (cover D C G Y he).b z v∈((variation T D h).fibre _).W j := by
    rw [weight_eq]
    exact (BoundaryTransport.fibers D C G Y T h Q (SchmidFrames.scale t he) j v).symm
  exact ⟨SchmidFrames.flat (flat D C G Y) (D.image.identify.cover_flat _) he,curve D C G Y he,
    fun z hz => HodgeComparison.curve_continuous (curve D C G Y he z hz),
    fun z t => b z t i.castSucc,fun z t => b z t i.succ⟩


end SharpPeriods.SchmidGeometric
