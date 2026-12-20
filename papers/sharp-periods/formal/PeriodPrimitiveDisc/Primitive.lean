module

public import PeriodPrimitiveDisc.Transport

@[expose] public section

/-!
# Primitive polarization on every original weight grade at the geometric limit
-/

noncomputable section

namespace SharpPeriods.PrimitiveDisc

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open SchmidGeometric (Frame bar low high)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical ComplexOrder Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraDisc (point Limit centers)
open PrimitiveBetti (value layer base primitive types form Comparison Polarized)
open SchmidCoordinates (Aligned)
variable (i : Fin l) {r : ℕ} (B : Frame T D C G Y Q i r)
  (Z : Mixed (P.lattice.carrier (point D C G Y z))) (v : Limit T D C G Y Q a ha Z)
local notation "ξ" => point D C G Y z
local notation "γ" => loop D C G Y a ha
local notation "H₀" => H D C G Y z
local notation "N₀" => AdmissibleBetti.NC P γ
local notation "V₀" => MixedComparison.V P ξ
local notation "U₀" => PrimitiveBetti.upper T ξ i
local notation "u₀" => k (Fin.val i)
local notation "N" => SchmidGeometric.N T D C G Y Q i B
local notation "F" => SchmidGeometric.pure T D h C G Y Q i B


include h v
theorem prepare : BoundaryTransport.R D C G Y T Q (M D C G Y Z) ∧ BoundaryMixed.NoJump T D C G.toGerm Q := by
  have w := BoundaryMixed.admissibleWeights T h
  have b := AdmissibleBetti.result w (KashiwaraDisc.conclusion D C G Y a ha)
  have p : ∃! U,Limit T D C G Y Q a ha U := ⟨Z,v,fun _ u => KashiwaraBetti.unique b _ u v⟩
  have q := (KashiwaraDisc.limit_result T D h C G Y Q a ha).1.mp p
  refine ⟨(BoundaryTransport.relative_iff D C G Y T h Q a ha _).mpr ⟨q.1,?_⟩,
    KashiwaraRank.no_jump T D h C G Y Q (KashiwaraRank.balanced T D h C G Y Q a ha q.1 q.2)⟩
  exact (funext (fun j => Submodule.map_comap_eq_of_surjective (H₀).surjective (Z.W j))).trans
    ((b.solution _).mp v.2.1).2

theorem result (j : ℕ) : Comparison T i γ Z j ∧ PrimitiveBetti.Polarized T i γ Z j := by
  obtain ⟨m,n⟩ := prepare T D h C G Y Q a ha Z v
  have u : Monotone (W D C G Y T Q) := (BoundaryConnection.graded T D h C G.toGerm Q).2.1
  obtain ⟨r',B',x,g,y⟩ := SchmidCoordinates.verified.frame u m i
  have t := SchmidPrimitive.verified.variation (SchmidGeometric.deck T D h C G Y Q i B')
    (y.smul turn Exponential.turn_ne_zero) (SchmidGeometric.nil T D h C G Y Q i B')
    (SchmidDisc.flags T D h C G Y Q a ha i B' n)
  have p := PrimitiveBetti.verified T D h ξ γ Z (SaitoNearby.canonical T D h C G Y Q a ha v).2 i j
  exact ⟨p.2.1,p.2.2.mp (relations T D h C G Y Q a ha i B' Z v g t j)⟩


end SharpPeriods.PrimitiveDisc
