module

public import PeriodSchmidGeometric.Moving

@[expose] public section

/-!
# The actual geometric residue gives the deck isometry on each weight quotient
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

abbrev N := turn • SchmidFrames.induced B Q.B
def pure : Hodge.Flag Hodge.upper r (T.n i) := ((moving T D h C G Y Q i).pure B).flag

include h
theorem stable (j : Fin (l+1)) : BoundaryTransport.Preserves (W D C G Y T Q j) Q.B :=
  ((BoundaryConnection.extends_flags T D h C G.toGerm Q).2 j).2

theorem nil : IsNilpotent (N T D C G Y Q i B) := by
  obtain ⟨j,u⟩ := Q.labels.nil
  have v : IsNilpotent (SchmidFrames.induced B Q.B) :=
    ⟨j,SchmidFrames.index B (stable T D h C G Y Q i.castSucc) (stable T D h C G Y Q i.succ) u⟩
  exact v.smul _

theorem deck : SchmidPure.Deck (pure T D h C G Y Q i B) (N T D C G Y Q i B) := by
  apply (moving T D h C G Y Q i).deck B
  change NormedSpace.exp (turn • SchmidFrames.induced B Q.B)=B.matrix (Y.Mᵀ^e).mulVecLin
  rw [SchmidFrames.deck_exp B Q.labels.nil (stable T D h C G Y Q i.castSucc) (stable T D h C G Y Q i.succ),
    Q.deck,← transpose_pow]
  rfl

theorem project (w : ℂ) (v : Vec C.r) (u : v∈high T D C G Y Q i) :
    B.q (v ᵥ* BoundaryDisc.power Q.B (w*turn))=NormedSpace.exp (w • N T D C G Y Q i B) *ᵥ B.q v := by
  rw [SchmidFrames.projected B Q.labels.nil (stable T D h C G Y Q i.castSucc)
    (stable T D h C G Y Q i.succ) _ u,N,smul_smul]


end SharpPeriods.SchmidGeometric
