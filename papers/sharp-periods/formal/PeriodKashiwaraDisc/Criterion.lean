module

public import PeriodKashiwaraDisc.Horizontal
public import PeriodBoundaryInvariance

@[expose] public section

/-!
# Comparing the mixed limit to both disc conditions
-/

noncomputable section

namespace SharpPeriods.KashiwaraDisc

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


open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S)) (hg : Near g C.U G.toGerm)

abbrev Graded := KashiwaraBetti.Graded (F T D C G Y Q z) (down T D h C G Y Q z)
  (loop D C G Y a ha) (weights T) (centers k)
abbrev Limit := KashiwaraBetti.Limit (F T D C G Y Q z) (loop D C G Y a ha) (weights T) (centers k)

include h
theorem limit_result : KashiwaraBetti.Result (F T D C G Y Q z) (down T D h C G Y Q z)
    (loop D C G Y a ha) (weights T) (centers k) :=
  KashiwaraBetti.verified.limit (BoundaryMixed.admissibleWeights T h) (conclusion D C G Y a ha) _ _
    (ends T D h C G Y Q z) (transverse T D h C G Y Q a ha)

theorem relative :
    (∃ J,BoundaryTransport.R D C G Y T Q J) ↔ AdmissibleBetti.C2 (loop D C G Y a ha) (weights T) (centers k) := by
  constructor
  · rintro ⟨J,j⟩
    exact ((BoundaryTransport.relative_iff D C G Y T h Q a ha J).mp j).1
  intro v
  let R := AdmissibleBetti.MC (loop D C G Y a ha) (weights T) (centers k)
  let J := fun i => (R i).comap (H D C G Y z).toLinearMap
  refine ⟨J,(BoundaryTransport.relative_iff D C G Y T h Q a ha J).mpr ⟨v,funext fun i => ?_⟩⟩
  exact Submodule.map_comap_eq_of_surjective (H D C G Y z).surjective _

include hg
theorem criterion :
    (∃! Z,Limit T D C G Y Q a ha Z) ↔ BoundaryMixed.C2 T g ∧ Graded T D h C G Y Q a ha := by
  have t := (BoundaryTransport.all D C G Y T h Q g hg).1.trans (relative T D h C G Y Q a ha)
  rw [t]
  exact (limit_result T D h C G Y Q a ha).1

theorem both :
    (BoundaryMixed.Passes T D g ∧ Graded T D h C G Y Q a ha) ↔
      BoundaryMixed.NoJump T D C G.toGerm Q ∧ ∃! Z,Limit T D C G Y Q a ha Z := by
  rw [criterion T D h C G Y Q a ha g hg,BoundaryMixed.Passes,and_assoc]
  exact and_congr_left fun _ => ((BoundaryInvariance.local_test T h h C G.toGerm g hg).trans
    (BoundaryMixed.unipotent T D C _ h Q)).trans (BoundaryMixed.rank_iff _ _ _ _ _ h)


end SharpPeriods.KashiwaraDisc
