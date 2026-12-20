module

public import PeriodSchmidDisc.Rank

@[expose] public section

/-!
# The limiting flags of each weight quotient satisfy the pure limit theorem
-/

noncomputable section

namespace SharpPeriods.SchmidDisc

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open SchmidGeometric (Frame bar low high)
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

open SchmidGeometric (N pure)
variable (p : ℤ)
include h
theorem forward (v : Vec C.r) (t : v∈F T D C G Y Q p) :
    turn • Q.B.vecMulLinear v∈F T D C G Y Q (p-1) := by
  have a := ((BoundaryConnection.extends_flags T D h C G.toGerm Q).1 (p-1)).2
  rw [sub_add_cancel] at a
  exact Submodule.smul_mem _ _ (a t)

include a ha in
theorem backward (v : Vec C.r) (t : v∈Gbar T D C G Y Q z p) :
    turn • Q.B.vecMulLinear v∈Gbar T D C G Y Q z (p-1) := by
  have e := SchmidGeometric.real_turn D C G Y Q a ha 1 v
  rw [star_one,one_mul] at e
  change bar D C G Y z (turn • Q.B.vecMulLinear v)∈F T D C G Y Q (p-1)
  rw [e]
  exact forward T D h C G Y Q p _ t

theorem crosses {A E : Submodule ℂ (Vec C.r)}
    (g : ∀ v∈A,turn • Q.B.vecMulLinear v∈E) :
    B.layer A ≤ (B.layer E).comap (N T D C G Y Q i B).mulVecLin := by
  have t (j : Fin (l+1)) : MapsTo (turn • Q.B.vecMulLinear) (W D C G Y T Q j) (W D C G Y T Q j) :=
    fun v h' => Submodule.smul_mem _ _ (SchmidGeometric.stable T D h C G Y Q j v h')
  have w := B.lowers (turn • Q.B.vecMulLinear) (t _) (t _) g
  rwa [B.matrix_smul] at w

include a ha
theorem flags (n : BoundaryMixed.NoJump T D C G.toGerm Q) :
    SchmidPure.LimitFlags (pure T D h C G Y Q i B) (N T D C G Y Q i B)
      (first T D C G Y Q i B) (second T D C G Y Q i B z) := by
  refine ⟨?_,?_,dimensions T D h C G Y Q i B n (a.source ▸ ha 0),
    fun p => ⟨_,upper_lift T D h C G Y Q i B n p⟩,
    fun p => ⟨_,lower_lift T D h C G Y Q a ha i B n p⟩⟩
  · intro p
    unfold first
    rw [show T.a i+(p+ -1)=T.a i+p-1 by omega]
    exact crosses T D h C G Y Q i B (forward T D h C G Y Q _)
  intro p
  unfold second
  rw [show k i.val+1-(T.a i+(p+1))=k i.val+1-(T.a i+p)-1 by omega]
  exact crosses T D h C G Y Q i B (backward T D h C G Y Q a ha _)


end SharpPeriods.SchmidDisc
