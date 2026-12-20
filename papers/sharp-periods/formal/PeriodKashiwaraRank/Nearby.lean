module

public import PeriodKashiwaraRank.Rigidity
public import PeriodMixedFlags.Growth

@[expose] public section

/-!
# Symmetry of the nearby Hodge numbers from the given polarizations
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



abbrev varies (t : ℂ) (p : ℤ) := BoundaryMixed.actual D C G.toGerm Q (T.G p) t
abbrev variesW (t : ℂ) (i : Fin (l+1)) := BoundaryMixed.actual D C G.toGerm Q (T.W i) t
abbrev central (p : ℤ) := limit D C G.toGerm Q (T.G p)
abbrev centralW (i : Fin (l+1)) := limit D C G.toGerm Q (T.W i)

include h
theorem ordinary (x : Schemes.Point S) (i : Fin l) :
    Balanced (fun p => T.G p x) (T.W i.castSucc x) (T.W i.succ x) (k i.val) := by
  intro p
  let q := k i.val+1-p
  have n := T.index i
  have j : MixedStrictness.level (T.n i) (T.a i) p+MixedStrictness.level (T.n i) (T.a i) q=T.n i+1 := by
    dsimp only [MixedStrictness.level,q]
    omega
  have e := MixedFlags.balance T.graded h.rising (BoundaryMixed.decreases T h) x i p q j
  let U := T.W i.succ x
  let L := T.W i.castSucc x
  let P₁ := T.G p x
  let P₂ := T.G q x
  change Module.finrank ℂ ↥(U⊓P₁)+Module.finrank ℂ ↥(U⊓P₂)+Module.finrank ℂ L=
    Module.finrank ℂ ↥(L⊓P₁)+Module.finrank ℂ ↥(L⊓P₂)+Module.finrank ℂ U at e
  change jump L U P₁+jump L U P₂=dim U-dim L
  unfold jump
  rw [inf_comm P₁ U,inf_comm P₁ L,inf_comm P₂ U,inf_comm P₂ L]
  unfold dim
  omega

theorem nearby : ∀ᶠ t in 𝓝[≠] (0:ℂ),∀ i : Fin l,Balanced (varies T D C G Y Q t)
    (variesW T D C G Y Q t i.castSucc) (variesW T D C G Y Q t i.succ) (k i.val) := by
  filter_upwards [BoundaryDisc.near (c:=c/e)] with z hz i
  let x := G.point (z^e)
  let d := BoundaryMixed.read D.image C x
  let v := BoundaryLattice.right _ (BoundaryDisc.invertible (BoundaryDisc.ramify Y he) Q.B hz)
  exact (transport _ _ _ v _).mpr ((transport _ _ _ d _).mpr (ordinary T D h _ i))


end SharpPeriods.KashiwaraRank
