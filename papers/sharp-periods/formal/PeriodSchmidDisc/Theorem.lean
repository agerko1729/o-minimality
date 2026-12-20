module

public import PeriodSchmidDisc.Every

@[expose] public section

/-!
# The mixed limit theorem for arbitrary graded-polarizable geometric variations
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


open KashiwaraDisc (Graded Limit)
open RelativeBetti.Monodromy (punctured)
open RelativeBetti.DiscMonodromy (Near Meromorphic)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S))

structure Result : Prop where
  graded : BoundaryMixed.Passes T D g → Graded T D h C G Y Q a ha
  unique : BoundaryMixed.Passes T D g ↔ ∃! Z,Limit T D C G Y Q a ha Z
  exists_iff : BoundaryMixed.Passes T D g ↔ ∃ Z,Limit T D C G Y Q a ha Z

theorem result (v : Near g C.U G.toGerm) : Result T D h C G Y Q a ha g :=
  ⟨pure_grades T D h C G Y Q a ha g v,criterion T D h C G Y Q a ha g v,
    fun p => ((criterion T D h C G Y Q a ha g v).mp p).exists,
    KashiwaraRank.admissible T D h C G Y Q a ha g v⟩

structure Claims : Prop where
  disc : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
    (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
    {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
    {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (g : C(punctured b,Schemes.Point S)),
    Near g C.U G.toGerm → Result T D h C G Y Q a ha g
  charts : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d),MixedFlags.Accepted T D →
    ∀ {b : ℝ} (g : C(punctured b,Schemes.Point S)), Meromorphic g →
      (BoundaryMixed.Passes T D g ↔ Once T D g) ∧ (BoundaryMixed.Passes T D g ↔ Every T D g)
  boundary : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d),MixedFlags.Accepted T D →
      (BoundaryMixed.Both T D ↔ ∀ (b : ℝ) (g : C(punctured b,Schemes.Point S)), Meromorphic g → Once T D g)

theorem verified : Claims := ⟨@result,@charts,@all⟩


end SharpPeriods.SchmidDisc
