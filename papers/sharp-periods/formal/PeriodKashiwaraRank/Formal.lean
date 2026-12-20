module

public import PeriodKashiwaraRank.Nearby

@[expose] public section

/-!
# Upper semicontinuity on the actual canonical lattice
-/

noncomputable section

namespace SharpPeriods.KashiwaraRank

open Set Function Filter AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm



open BoundarySpaces (Realizes Sub Family)
open BoundaryLattice (place)
open CurveTest.DiscGerm (K)
variable {r : ℕ} {A B : Sub K r} {U V : Family r}

theorem fixed (u : Realizes A U) : ∀ᶠ z in 𝓝[≠] (0:ℂ),dim (U z)=dim (place.limit A) := by
  filter_upwards [u.rank] with z hz
  unfold dim
  rw [hz,place.rank]

theorem bounded (u : Realizes A U) (v : Realizes B V) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ),dim (U z ⊓ V z)≤dim (place.limit A ⊓ place.limit B) := by
  have t : Monotone (place.limit : Sub K r → Sub ℂ r) := fun _ _ a => Submodule.map_mono (Submodule.comap_mono a)
  have s := Submodule.finrank_mono (show place.limit (A⊓B)≤place.limit A⊓place.limit B from
    le_inf (t inf_le_left) (t inf_le_right))
  filter_upwards [fixed (u.inf v)] with z hz
  exact hz.le.trans (Int.ofNat_le.mpr s)

include h
theorem no_jump (b : ∀ i : Fin l,Balanced (central T D C G Y Q)
    (centralW T D C G Y Q i.castSucc) (centralW T D C G Y Q i.succ) (k i.val)) :
    BoundaryMixed.NoJump T D C G.toGerm Q := by
  have g (p) := BoundaryMixed.realizes_frame D C G.toGerm Q (h.filtered.step p)
  have w (i) := BoundaryMixed.realizes_frame D C G.toGerm Q (BoundaryMixed.weight T h i)
  have j : centralW T D C G Y Q 0=⊥ := (BoundaryConnection.graded T D h C G.toGerm Q).2.2.2.2.1
  have t := rigidity _ _ _ _ _ _ j b (nearby T D h C G Y Q)
    (fun i => fixed (w i)) (fun i p => bounded (g p) (w i))
  exact fun i p => (t i p).mono (fun _ v => Int.ofNat_inj.mp v)


end SharpPeriods.KashiwaraRank
