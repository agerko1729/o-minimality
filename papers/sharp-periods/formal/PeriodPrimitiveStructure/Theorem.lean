module

public import PeriodPrimitiveStructure.Power
public import PeriodPrimitiveDisc.Theorem

@[expose] public section

/-!
# Primitive Hodge structures and monodromy bounds for every admissible disc
-/

noncomputable section

namespace SharpPeriods.PrimitiveStructure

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


open RelativeBetti.DiscMonodromy (Near Meromorphic)
open RelativeBetti.Monodromy (punctured)
def Full := PrimitiveDisc.Full T D h C G Y Q a ha Z ∧ (∀ i',Grade T i' γ Z) ∧
  ∀ a' b',Amplitude T a' b' → Whole γ Z a' b'

theorem of_full (p : PrimitiveDisc.Full T D h C G Y Q a ha Z) : Full T D h C G Y Q a ha Z := by
  have w := p.1.1.2
  have f (i' : Fin l) : Grade T i' γ Z := grade T D h i' γ Z w (p.2 i')
  exact ⟨p,f,whole T D h γ Z w p.1.1.1.2.1 (KashiwaraDisc.conclusion D C G Y a ha) f⟩

variable {b : ℝ} (g : C(punctured b,Schemes.Point S))
theorem criterion (n : Near g C.U G.toGerm) :
    BoundaryMixed.Passes T D g ↔ ∃! Z,Full T D h C G Y Q a ha Z := by
  constructor
  · intro t
    obtain ⟨U,w,j⟩ := (PrimitiveDisc.criterion T D h C G Y Q a ha g n).mp t
    exact ⟨U,of_full T D h C G Y Q a ha U w,fun _ t' => j _ t'.1⟩
  rintro ⟨U,w,_⟩
  exact (SchmidDisc.result T D h C G Y Q a ha g n).exists_iff.mpr ⟨U,w.1.1.1.1⟩

def Every := ∀ (c' : ℝ) (u : BoundaryInvariance.Frame D c'),
  Near g u.C.U u.A.toGerm → ∀ (t : ℕ) (ht : 0<t) (J : u.Chart ht {0})
    (z : ℂ) (q : Path z (z+1)) (hq : upper q),∃! Z,Full T D h u.C u.A u.Y J q hq Z

theorem every (n : Meromorphic g) : BoundaryMixed.Passes T D g ↔ Every T D h g := by
  constructor
  · intro v c' u r t ht J z q hq
    exact (criterion T D h u.C u.A u.Y J q hq g r).mp v
  intro t
  apply (SchmidDisc.charts T D h g n).2.mpr
  intro c' u r i j J z q hq
  exact (SchmidDisc.criterion T D h u.C u.A u.Y J q hq g r).mp
    ((criterion T D h u.C u.A u.Y J q hq g r).mpr (t _ u r i j J z q hq))

structure Claims : Prop where
  strict : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
    (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
    {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
    {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (g : C(punctured b,Schemes.Point S)),
    Near g C.U G.toGerm → (BoundaryMixed.Passes T D g ↔ ∃! Z,Full T D h C G Y Q a ha Z)
  global : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D),
    BoundaryMixed.Both T D ↔ ∀ (b : ℝ) (g : C(punctured b,Schemes.Point S)),Meromorphic g → Every T D h g

theorem verified : Claims := ⟨@criterion,fun T D h =>
  ⟨fun v b g n => (every T D h g n).mp (v b g n),fun v b g n => (every T D h g n).mpr (v b g n)⟩⟩


end SharpPeriods.PrimitiveStructure
