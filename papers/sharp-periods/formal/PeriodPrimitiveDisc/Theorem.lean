module

public import PeriodPrimitiveDisc.Range

@[expose] public section

/-!
# The polarized primitive limit on relative cohomology for any accepted variation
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


open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)

def Full := SaitoInvariant.Full T D h C G Y Q a ha Z ∧ ∀ (i' : Fin l) (j : ℕ),
  Comparison T i' γ Z j ∧ PrimitiveBetti.Polarized T i' γ Z j ∧
  ∀ (p : ℤ) (x : V₀),x∈types T i' γ Z j p → x∉base T i' Z j → T.a i'≤p ∧ p≤T.a i'+T.n i'

theorem criterion {b : ℝ} (g : C(punctured b,Schemes.Point S)) (q : Near g C.U G.toGerm) :
    BoundaryMixed.Passes T D g ↔ ∃! Z,Full T D h C G Y Q a ha Z := by
  let _ : NeZero e := ⟨he.ne'⟩
  constructor
  · intro t
    obtain ⟨U,b',j⟩ := (SaitoInvariant.criterion T D h C G Y Q a ha g q).mp t
    refine ⟨U,⟨b',fun i' j' => ?_⟩,fun _ t' => j _ t'.1⟩
    have p := result T D h C G Y Q a ha i' U b'.1.1 j'
    exact ⟨p.1,p.2,fun v' _ => support T D h C G Y Q a ha i' U b'.1.1 j' v'⟩
  rintro ⟨U,b',_⟩
  exact (SchmidDisc.result T D h C G Y Q a ha g q).exists_iff.mpr ⟨U,b'.1.1.1⟩

def Claims : Prop := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (g : C(punctured b,Schemes.Point S)),
  Near g C.U G.toGerm → (BoundaryMixed.Passes T D g ↔ ∃! Z,Full T D h C G Y Q a ha Z)

theorem verified : Claims := @criterion


end SharpPeriods.PrimitiveDisc
