module

public import PeriodSchmidGeometric.Untwist

@[expose] public section

/-!
# Comparison of both untwisted flags with the positive Hodge decomposition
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

variable (i : Fin l) {r : ℕ} (B : Frame T D C G Y Q i r)

open SchmidPure (height family)
open SchmidScale (travel)
variable {t : ℝ} (ht : 1≤t) (p : ℤ) {v : Vec C.r} (u : v∈high T D C G Y Q i)
abbrev Z := Complex.I • N T D C G Y Q i B
abbrev U := family (pure T D h C G Y Q i B)

include ht u
theorem first (x : v∈BoundaryMixed.actual D C G.toGerm Q (T.G (T.a i+p)) (parameter c e (height t))) :
    travel t (Z T D C G Y Q i B) (offset c e) *ᵥ B.q v∈(U T D h C G Y Q i B t).top p := by
  let w := height t
  have g := twist D C G Y Q (SchmidPure.high ht) _ x
  have l := (stable T D h C G Y Q i.succ).power (coord c e w) v u
  have f := fixed T D h C G Y Q i B (T.a i+p) (SchmidPure.high ht) _ l g
  have m := project T D h C G Y Q i B (time c e w) v u
  rw [time_mul,tilted,mul_smul] at m
  rw [level,add_sub_cancel_left,m] at f
  exact SchmidPure.left _ ht p _ f

include a ha
theorem second (hz : 0<z.im)
    (x : v∈BoundaryMixed.actual D C G.toGerm Q (T.G (k i.val+1-(T.a i+p))) (parameter c e (height t))) :
    travel t (-Z T D C G Y Q i B) (star (offset c e)) *ᵥ B.q (bar D C G Y z v)∈(U T D h C G Y Q i B t).bottom p := by
  let w := height t
  let y := v ᵥ* BoundaryDisc.power Q.B (coord c e w)
  have g := twist D C G Y Q (SchmidPure.high ht) _ x
  have l := (stable T D h C G Y Q i.succ).power (coord c e w) v u
  have j : MixedStrictness.starV P _ (H D C G Y (e*w) (bar D C G Y z y))∈T.G (k i.val+1-(T.a i+p)) _ := by
    rw [← constant D C G Y hz (SchmidFrames.scale (SchmidPure.high ht) he),invol]
    exact g
  have f := zero T D h C G Y Q i B (T.a i+p) (SchmidPure.high ht) _
    (real_weight T D h C G Y Q hz i.succ l) j
  have m := project_bar T D h C G Y Q a ha i B hz (time c e w) v u
  rw [time_mul,tilted_bar,mul_smul,neg_smul] at m
  rw [level,add_sub_cancel_left,m] at f
  exact SchmidPure.right _ ht p _ f


end SharpPeriods.SchmidGeometric
