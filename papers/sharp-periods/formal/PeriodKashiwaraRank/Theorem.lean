module

public import PeriodKashiwaraRank.Limit

@[expose] public section

/-!
# A rational mixed Hodge limit forces local freeness of all double grades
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


open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S)) (hg : Near g C.U G.toGerm)

structure Result : Prop where
  ranks : BoundaryMixed.Free T D C G.toGerm Q ↔ Symmetry T D C G Y Q
  valid : (∃ Z,Limit T D C G Y Q a ha Z) → BoundaryMixed.Passes T D g
  full : (∃! Z,Limit T D C G Y Q a ha Z) ↔ BoundaryMixed.Passes T D g ∧ Graded T D h C G Y Q a ha
  reduced : (BoundaryMixed.C2 T g ∧ Graded T D h C G Y Q a ha) ↔
    BoundaryMixed.Passes T D g ∧ Graded T D h C G Y Q a ha

theorem result (hg : Near g C.U G.toGerm) : Result T D h C G Y Q a ha g :=
  ⟨free T D h C G Y Q,admissible T D h C G Y Q a ha g hg,criterion T D h C G Y Q a ha g hg,
    (KashiwaraDisc.criterion T D h C G Y Q a ha g hg).symm.trans (criterion T D h C G Y Q a ha g hg)⟩

def Claims : Prop := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (g : C(punctured b,Schemes.Point S)),
  Near g C.U G.toGerm → Result T D h C G Y Q a ha g

theorem verified : Claims := @result


end SharpPeriods.KashiwaraRank
