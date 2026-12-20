module

public import PeriodSchmidGeometric.Operator

@[expose] public section

/-!
# Both Hodge filtrations are detected by the orthogonal projections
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


variable (i : Fin l) (p : ℤ)
open MixedStrictness (starV)

abbrev level := SchmidPure.level (T.n i) (p-T.a i)

theorem index : MixedStrictness.index D.image (algebraic T D h).steps i p=level T i p := by
  change min (p-(MixedFlags.filtered T D h).shift i).toNat (T.n i+1)=_
  rw [(MixedFlags.realizes T D h).1]

theorem opposite : level T i p+level T i (k i.val+1-p)=T.n i+1 := by
  have t := T.index i
  unfold level SchmidPure.level
  omega

variable (x : Schemes.Point S)
theorem step : ((variation T D h).fibre x).step i (level T i p)=T.W i.castSucc x ⊔ (T.W i.succ x ⊓ T.G p x) := by
  let A := algebraic T D h
  have u := MixedStrictness.fiber D.image A.steps A.graded x i p
  rw [index,flag_eq] at u
  change _=((variation T D h).fibre x).W i.castSucc ⊔ (((variation T D h).fibre x).W i.succ ⊓ T.G p x) at u
  rw [weight_eq,weight_eq] at u
  rw [← u]
  exact (A.graded.realizes.step x i (level T i p) (min_le_right _ _)).symm

theorem orthogonal (v w : MixedComparison.V P x) (a : v∈T.W i.succ x) (b : w∈T.W i.succ x)
    (f : v∈((variation T D h).fibre x).step i (level T i p))
    (g : starV P x w∈T.G (k i.val+1-p) x) : ((variation T D h).fibre x).form i v w=0 := by
  let A := algebraic T D h
  let t := A.graded
  let v' : MixedStrictness.upper D.image A.steps x i := ⟨v,(weight_eq T D h x i.succ).ge a⟩
  let w' : MixedStrictness.upper D.image A.steps x i := ⟨w,(weight_eq T D h x i.succ).ge b⟩
  have j := t.induces x i
  have m := (j.step _ (show level T i p≤T.n i+1 from min_le_right _ _) v').mp f
  have z := (MixedStrictness.bar_iff D.image A.steps t x i A.rational (k i.val+1-p)
    (MixedStrictness.pr D.image A.steps x i w')).mpr ⟨w',(flag_eq T D h x _).ge g,rfl⟩
  rw [index,MixedStrictness.reverse (t.H x i) _ _ (opposite T i p)] at z
  exact (j.pairing v' w').trans (SchmidFrames.skew_tail _ _ m z)


end SharpPeriods.SchmidGeometric
