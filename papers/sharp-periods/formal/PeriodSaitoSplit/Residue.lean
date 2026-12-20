module

public import PeriodSaitoSplit.Rigid
public import PeriodBoundaryProjection

@[expose] public section

/-!
# A fiberwise splitting commutes with monodromy and its nilpotent residue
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
open BoundaryProjection (Inter)
variable {i : Fin (l+1)} (s : Split T i) (f : Module.End ℂ (Vec C.r))
  (b : ∀w:Ω,Lift T D C G Y Q i w f)
def projection (x : Schemes.Point S) := (s x).choose

theorem same {x y : Schemes.Point S} (g : x=y) {v : V P x} {w : V P y} (j : HEq v w) :
    HEq (projection T s x v) (projection T s y w) := by
  subst y
  rw [eq_of_heq j]

include h b
theorem compare (w : ℂ) (t : 0<w.im) (v : Vec C.r) :
    E w (f v)=projection T s (ξ w) (E w v) := by
  have k := (WeightRetractions.transfer (E w) (lattice D C G Y (z:=Complex.I) (by simp) t)
    (BoundaryTransport.fibers D C G Y T h Q t i) (G:=fun p => T.G p (ξ w)) (fun _ _ => Iff.rfl)).mp (b ⟨w,t⟩)
  have y : (E w).conj f=projection T s (ξ w) := (s _).choose_spec.2 _ k
  rw [←y,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

include s in
theorem deck : Inter f Y.M Y.M := by
  let w := Complex.I
  have u : 0<w.im := by simp [w]
  have v : 0<(w+1).im := by simp [w]
  let A := SchmidGeometric.flat D C G Y
  have d (x) : HEq (E (w+1) (x ᵥ* Y.M)) (E w x) := by
    rw [←mulVec_transpose];exact A.shift w u x
  intro x
  apply (E (w+1)).injective
  rw [compare T D h C G Y Q s f b (w+1) v]
  have m := same T s (A.periodic w u) (d x)
  have a := (compare T D h C G Y Q s f b w u x).symm
  exact eq_of_heq (m.trans ((heq_of_eq a).trans (d (f x)).symm))

include s in
theorem residue : Inter f Q.B Q.B := by
  have r : Inter f (BoundaryDisc.power Q.B Exponential.turn) (BoundaryDisc.power Q.B Exponential.turn) := by
    rw [Q.deck]
    exact (deck T D h C G Y Q s f b).pow e
  exact r.residue BoundaryLattice.zero_separate Q.labels Q.labels


end SharpPeriods.SaitoSplit
