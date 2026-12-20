module

public import PeriodSchmidGeometric.Filtrations

@[expose] public section

/-!
# Testing a horizontal vector without changing the chosen representatives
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

open MixedStrictness (starV)
variable (p : ℤ) {w : ℂ} (t : w∈Hodge.upper) (v : Vec C.r) (u : v∈high T D C G Y Q i)
include t u h

theorem difference : (cover D C G Y he).b w v-SchmidFrames.lift (cover D C G Y he) B w (B.q v)
    ∈ ((variation T D h).fibre _).W i.castSucc := by
  have f := ((moving T D h C G Y Q i).low w t _).mp (B.residue u)
  rwa [map_sub] at f

theorem fixed (a : H D C G Y (e*w) v∈T.G p _) :
    (pure T D h C G Y Q i B).P (level T i p) w *ᵥ B.q v=B.q v := by
  let j := moving T D h C G Y Q i
  apply (j.space B t (min_le_right _ _) _).mpr
  apply (((variation T D h).fibre _).mem_iff i (difference T D h C G Y Q i B t v u) _).mp
  change (cover D C G Y he).b w v∈((variation T D h).fibre _).step i (level T i p)
  rw [step]
  exact Submodule.mem_sup_right ⟨(BoundaryTransport.fibers D C G Y T h Q (SchmidFrames.scale t he) i.succ v).mpr u,a⟩

theorem zero (a : starV P _ (H D C G Y (e*w) v)∈T.G (k i.val+1-p) _) :
    (pure T D h C G Y Q i B).P (level T i p) w *ᵥ B.q v=0 := by
  let j := moving T D h C G Y Q i
  apply j.kernel B t _ (min_le_right _ _) _
  intro x hx
  have f := (j.basis B t).mem x
  have g := (j.high w t _).mp u
  let L := (variation T D h).fibre ((cover D C G Y he).p w)
  have y := L.descends i _ _ (SchmidFrames.lift (cover D C G Y he) B w x) _ f g (by simp)
    (difference T D h C G Y Q i B t v u)
  exact y.symm.trans (orthogonal T D h i p _ _ _ ((weight_eq T D h _ _).le f)
    ((weight_eq T D h _ _).le g) hx a)


end SharpPeriods.SchmidGeometric
