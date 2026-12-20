module

public import PeriodSchmidGeometric.Reality

@[expose] public section

/-!
# Real monodromy and the opposite sign on the conjugate exponential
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


open MixedStrictness (starV)
include a ha

theorem normalized (v : Vec C.r) :
    bar D C G Y z ((-(turn/(e:ℂ))) • Q.B.vecMulLinear v)=
      (-(turn/(e:ℂ))) • Q.B.vecMulLinear (bar D C G Y z v) := by
  apply (H D C G Y z).injective
  rw [reference,← BoundaryTransport.log D C G Y Q a ha,← BoundaryTransport.log D C G Y Q a ha,reference]
  exact (KashiwaraBetti.real_log P (loop D C G Y a ha) _).symm

theorem real_turn (w : ℂ) (v : Vec C.r) :
    bar D C G Y z ((w*turn) • Q.B.vecMulLinear v)=(star w*turn) • Q.B.vecMulLinear (bar D C G Y z v) := by
  have u : (e:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt he)
  have t (w : ℂ) : w*turn=(w*(-(e:ℂ)))*(-(turn/(e:ℂ))) := by field_simp
  rw [t w,t (star w),mul_smul (w*(-(e:ℂ))),LinearMap.map_smulₛₗ,normalized D C G Y Q a ha,
    smul_smul,map_mul,map_neg,map_natCast]
  rfl
variable (i : Fin l) {r : ℕ} (B : Frame T D C G Y Q i r)

include h
theorem project_bar (hz : 0<z.im) (w : ℂ) (v : Vec C.r) (u : v∈high T D C G Y Q i) :
    B.q (bar D C G Y z (v ᵥ* BoundaryDisc.power Q.B (w*turn)))=
      NormedSpace.exp ((star w) • N T D C G Y Q i B) *ᵥ B.q (bar D C G Y z v) := by
  let f := B.q.toAddMonoidHom.comp (bar D C G Y z).toAddMonoidHom
  have l := stable T D h C G Y Q i.castSucc
  have g := stable T D h C G Y Q i.succ
  obtain ⟨j,hj⟩ := Q.labels.nil
  have n : ((w*turn) • Q.B)^j=0 := by rw [smul_pow,hj,smul_zero]
  have m : ((star w) • N T D C G Y Q i B)^j=0 := by
    rw [N,smul_smul,smul_pow,SchmidFrames.index B l g hj,smul_zero]
  refine SchmidFrames.exp_intertwine f n m (g.smul _) ?_ u
  intro x hx
  change B.q (bar D C G Y z (x ᵥ* ((w*turn) • Q.B)))=_ *ᵥ B.q (bar D C G Y z x)
  rw [vecMul_smul]
  change B.q (bar D C G Y z ((w*turn) • Q.B.vecMulLinear x))=_
  rw [real_turn D C G Y Q a ha,map_smul,N,smul_smul,smul_mulVec]
  exact congrArg ((star w*turn) • ·)
    (B.acts Q.B.vecMulLinear l (real_weight T D h C G Y Q hz _ hx)).symm


end SharpPeriods.SchmidGeometric
