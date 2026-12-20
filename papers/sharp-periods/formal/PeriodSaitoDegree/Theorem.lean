module

public import PeriodSaitoDegree.Stalk

@[expose] public section

/-!
# The two boundary tests as existence on the specialized Betti data
-/

noncomputable section

namespace SharpPeriods.SaitoDegree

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
open FiltrationDegree (rank reverse reverse_bounded)
open KashiwaraWeights (Chain steps)
open KashiwaraRank (varies variesW central centralW)
local notation "ξ" => point D C G Y z
local notation "γ" => loop D C G Y a ha
local notation "V" => H D C G Y z


open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S))

theorem criterion (q : Near g C.U G.toGerm) :
    BoundaryMixed.Passes T D g ↔ ∃ Z,SaitoExact.Limit (data T D h C G Y Q a ha) Z := by
  simp only [identifies]
  exact (SchmidDisc.result T D h C G Y Q a ha g q).exists_iff

def Claims : Prop := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (g : C(punctured b,Schemes.Point S)),
  Near g C.U G.toGerm → (BoundaryMixed.Passes T D g ↔ ∃ Z,SaitoExact.Limit (data T D h C G Y Q a ha) Z)

theorem verified : Claims := @criterion


end SharpPeriods.SaitoDegree
