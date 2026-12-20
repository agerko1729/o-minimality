module

public import PeriodKashiwaraTate.Opposition

@[expose] public section

/-!
# Constancy of the single Tate degree on every specialized weight grade
-/

noncomputable section

namespace SharpPeriods.KashiwaraTate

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
open KashiwaraRank (central centralW varies variesW)



variable (t : Tate T)
include h t
theorem ordinary (s : Schemes.Point S) (i : Fin l) :
    Vanishes (fun p => T.G p s) (T.W i.castSucc s) (T.W i.succ s) (k i.val) := by
  intro p hp
  have m : (T.graded.H s i).pure.tail (MixedStrictness.level (T.n i) (T.a i) p)=⊥ := by
    apply bot_unique
    refine iSup₂_le fun j hj => (t.1 s i j ?_).le
    intro r
    have b := congrArg Fin.val r
    change j.val=T.n i+1-(j.val+1) at b
    have n := T.index i
    have u := j.isLt
    unfold MixedStrictness.level at hj
    omega
  have g := MixedFlags.growth T.graded h.rising (BoundaryMixed.decreases T h) s i p
  rw [m,finrank_bot,add_zero] at g
  change jump _ _ (T.G p s)=0
  rw [jump,inf_comm (T.G p s) (T.W _ s),inf_comm (T.G p s) (T.W _ s),sub_eq_zero]
  exact congrArg Int.ofNat g

theorem nearby : ∀ᶠ x in 𝓝[≠] (0:ℂ),∀ i : Fin l,Vanishes (varies T D C G Y Q x)
    (variesW T D C G Y Q x i.castSucc) (variesW T D C G Y Q x i.succ) (k i.val) := by
  filter_upwards [BoundaryDisc.near (c:=c/e)] with z hz i
  let x := G.point (z^e)
  let d := BoundaryMixed.read D.image C x
  let v := BoundaryLattice.right _ (BoundaryDisc.invertible (BoundaryDisc.ramify Y he) Q.B hz)
  exact (map _ _ _ _ v).mpr ((map _ _ _ _ d).mpr (ordinary T D h t _ i))

theorem at_zero (r : BoundaryMixed.NoJump T D C G.toGerm Q) (i : Fin l) :
    Vanishes (central T D C G Y Q) (centralW T D C G Y Q i.castSucc) (centralW T D C G Y Q i.succ) (k i.val) := by
  intro p hp
  obtain ⟨s,v,a,b⟩ := ((nearby T D h C G Y Q t).and ((r i.succ p).and (r i.castSucc p))).exists
  have t := v i p hp
  change (↑(Module.finrank ℂ _) : ℤ) - (↑(Module.finrank ℂ _) : ℤ)=0 at t
  dsimp only [varies,variesW] at t
  rw [a,b] at t
  exact t


end SharpPeriods.KashiwaraTate
