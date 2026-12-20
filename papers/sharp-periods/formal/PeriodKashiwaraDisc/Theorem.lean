module

public import PeriodKashiwaraDisc.Criterion

@[expose] public section

/-!
# Reduction to the pure limit theorem on a geometric stratum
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

structure Result : Prop where
  full : KashiwaraBetti.Result (F T D C G Y Q z) (down T D h C G Y Q z)
    (loop D C G Y a ha) (weights T) (centers k)
  relative : (∃! Z,Limit T D C G Y Q a ha Z) ↔ BoundaryMixed.C2 T g ∧ Graded T D h C G Y Q a ha
  both : (BoundaryMixed.Passes T D g ∧ Graded T D h C G Y Q a ha) ↔
    BoundaryMixed.NoJump T D C G.toGerm Q ∧ ∃! Z,Limit T D C G Y Q a ha Z

theorem result (hg : Near g C.U G.toGerm) : Result T D h C G Y Q a ha g :=
  ⟨limit_result T D h C G Y Q a ha,criterion T D h C G Y Q a ha g hg,both T D h C G Y Q a ha g hg⟩

def Claims : Prop := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (g : C(punctured b,Schemes.Point S)),
  Near g C.U G.toGerm → Result T D h C G Y Q a ha g

theorem verified : Claims := @result


end SharpPeriods.KashiwaraDisc
