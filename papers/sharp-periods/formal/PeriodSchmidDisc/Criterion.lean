module

public import PeriodSchmidDisc.Opposition

@[expose] public section

/-!
# The two boundary tests are equivalent to existence of the actual mixed limit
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


open KashiwaraDisc (Graded Limit centers)
open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S)) (hg : Near g C.U G.toGerm)

include h
theorem graded {M : ℤ → Submodule ℂ (Vec C.r)} (m : BoundaryTransport.R D C G Y T Q M)
    (n : BoundaryMixed.NoJump T D C G.toGerm Q) : Graded T D h C G Y Q a ha := by
  have hz : 0<z.im := a.source ▸ ha 0
  have w (v : Fin (l+1)) : (W D C G Y T Q v).map (H D C G Y z).toLinearMap=weights T _ v :=
    KashiwaraRank.weight T D h C G Y Q hz v
  have q (j : ℤ) : (M j).map (H D C G Y z).toLinearMap=AdmissibleBetti.MC (loop D C G Y a ha) (weights T) (centers k) j :=
    congrFun ((BoundaryTransport.relative_iff D C G Y T h Q a ha M).mp m).2 j
  intro i j
  apply opposed
  intro p
  have t := transport (H D C G Y z) (pair T D h C G Y Q a ha i m n j p)
  simp only [layer,mapped,low,high,w,q,bar_map] at t
  exact t

include hg
theorem pure_grades (s : BoundaryMixed.Passes T D g) : Graded T D h C G Y Q a ha := by
  obtain ⟨M,m⟩ := (BoundaryTransport.all D C G Y T h Q g hg).1.mp s.2
  have u := ((BoundaryInvariance.local_test T h h C G.toGerm g hg).trans
    (BoundaryMixed.unipotent T D C _ h Q)).mp s.1
  exact graded T D h C G Y Q a ha m ((BoundaryMixed.rank_iff _ _ _ _ _ h).mp u)

theorem criterion :
    BoundaryMixed.Passes T D g ↔ ∃! Z,Limit T D C G Y Q a ha Z :=
  ⟨fun s => (KashiwaraDisc.criterion T D h C G Y Q a ha g hg).mpr
    ⟨s.2,pure_grades T D h C G Y Q a ha g hg s⟩,
    fun v => KashiwaraRank.admissible T D h C G Y Q a ha g hg v.exists⟩


end SharpPeriods.SchmidDisc
