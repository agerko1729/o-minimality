module

public import PeriodKashiwaraTate.Ranks

@[expose] public section

/-!
# Local freeness is necessary and sufficient for the unique mixed Tate limit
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



abbrev SimpleLimit (z : ℂ) :=
  ∀ i : Fin l,Simple (F T D C G Y Q z) (weights T (point D C G Y z) i.castSucc)
    (weights T (point D C G Y z) i.succ) (k i.val)

variable (t : Tate T)
include h t
theorem simple_limit (v : 0<z.im) (r : BoundaryMixed.NoJump T D C G.toGerm Q) : SimpleLimit T D C G Y Q z := by
  let x := point D C G Y z
  have := MixedFlags.finite P x
  intro i
  apply simple _ _ _ _ (h.rising i x)
  · have a := (map _ _ _ _ (H D C G Y z)).mpr (at_zero T D h C G Y Q t r i)
    rw [KashiwaraRank.weight T D h C G Y Q v,KashiwaraRank.weight T D h C G Y Q v] at a
    exact a
  have a := (KashiwaraRank.transport _ _ _ (H D C G Y z) _).mpr (KashiwaraRank.symmetry T D h C G Y Q r i)
  rw [KashiwaraRank.weight T D h C G Y Q v,KashiwaraRank.weight T D h C G Y Q v] at a
  exact a

theorem graded (r : SimpleLimit T D C G Y Q z) : Graded T D h C G Y Q a ha := by
  have w := BoundaryMixed.admissibleWeights T h
  have j := monodromy T D h t (KashiwaraDisc.conclusion D C G Y a ha)
  unfold Graded KashiwaraBetti.Graded
  rw [j.2.2]
  exact opposed _ _ _ (w.increases _) (indices T) _ _
    (fun i => (RationalHodge.rational_iff _ _).mpr (w.defined _ i)) t.2 r

theorem numerical : (∃! Z,Limit T D C G Y Q a ha Z) ↔ BoundaryMixed.NoJump T D C G.toGerm Q := by
  rw [(KashiwaraDisc.limit_result T D h C G Y Q a ha).1]
  have j := monodromy T D h t (KashiwaraDisc.conclusion D C G Y a ha)
  exact ⟨fun v => KashiwaraRank.no_jump T D h C G Y Q (KashiwaraRank.balanced T D h C G Y Q a ha v.1 v.2),
    fun r => ⟨j.1,graded T D h C G Y Q a ha t (simple_limit T D h C G Y Q t (a.source ▸ ha 0) r)⟩⟩


end SharpPeriods.KashiwaraTate
