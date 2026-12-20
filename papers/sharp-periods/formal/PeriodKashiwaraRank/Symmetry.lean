module

public import PeriodKashiwaraRank.Formal

@[expose] public section

/-!
# Local freeness is equivalent to symmetry on the limiting weight grades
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



def Symmetry := ∀ i : Fin l,Balanced (central T D C G Y Q)
  (centralW T D C G Y Q i.castSucc) (centralW T D C G Y Q i.succ) (k i.val)

include h
theorem symmetry (u : BoundaryMixed.NoJump T D C G.toGerm Q) : Symmetry T D C G Y Q := by
  have w (j) := fixed (BoundaryMixed.realizes_frame D C G.toGerm Q (BoundaryMixed.weight T h j))
  have f (j p) : ∀ᶠ z in 𝓝[≠] (0:ℂ),dim (varies T D C G Y Q z p ⊓ variesW T D C G Y Q z j)=
      dim (central T D C G Y Q p ⊓ centralW T D C G Y Q j) :=
    (u j p).mono fun _ e => congrArg Int.ofNat e
  intro i p
  let q := k i.val+1-p
  have t : ∀ᶠ z in 𝓝[≠] (0:ℂ),jump (centralW T D C G Y Q i.castSucc) (centralW T D C G Y Q i.succ)
      (central T D C G Y Q p)+jump (centralW T D C G Y Q i.castSucc) (centralW T D C G Y Q i.succ)
      (central T D C G Y Q q)=dim (centralW T D C G Y Q i.succ)-dim (centralW T D C G Y Q i.castSucc) := by
    filter_upwards [nearby T D h C G Y Q,f i.succ p,f i.castSucc p,f i.succ q,f i.castSucc q,w i.succ,w i.castSucc]
      with z hz j m v b c d
    have g := hz i p
    unfold jump at g ⊢
    change dim (variesW T D C G Y Q z i.succ)=dim (centralW T D C G Y Q i.succ) at c
    change dim (variesW T D C G Y Q z i.castSucc)=dim (centralW T D C G Y Q i.castSucc) at d
    rw [← j,← m,← v,← b,← c,← d]
    exact g
  exact t.exists.choose_spec

theorem free : BoundaryMixed.Free T D C G.toGerm Q ↔ Symmetry T D C G Y Q :=
  (BoundaryMixed.rank_iff _ _ _ _ _ h).trans ⟨symmetry T D h C G Y Q,no_jump T D h C G Y Q⟩


end SharpPeriods.KashiwaraRank
