module

public import PeriodSaitoSplit.Opposition
public import PeriodSaitoSplit.Admissible
public import PeriodDeligneSystems

@[expose] public section

/-!
# Rational splitting on the ordinary Betti fibers suffices in every Hodge type
-/

noncomputable section

namespace SharpPeriods.SaitoSplit

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods
open BoundaryTransport (Tube H W loop)
open BoundaryMixed (weights limit Solution)
open Hodge (Vec)
open MixedComparison (V)
open KashiwaraDisc (point)
open RelativeBetti.Monodromy (upper)
open WeightRetractions (Bundle Preserves Retracts)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)

open DeligneGeometry (Mixed Opposed)
open SchmidGeometric (algebraic)
open SaitoDegree (original)
open KashiwaraDisc (centers)
variable (x : Schemes.Point S)
local notation "J" => algebraic T D h
local notation "A" => MixedStrictness.System.opposed (PerverseMorphisms.Flags.system J) x
def stalk : Mixed (P.lattice.carrier x) where
  full := P.lattice.full x
  W := original T x
  F := hodge T x
  up := (SaitoDegree.chain T D h x).bounded.mono
  down := decreasing T D h x
  bounds := ⟨(SaitoDegree.chain T D h x).bounded.first,(SaitoDegree.chain T D h x).bounded.last⟩
  ends := by obtain ⟨a,b,u⟩ := BoundaryMixed.ends T h;exact ⟨⟨a,(u x).1⟩,⟨b,(u x).2⟩⟩
  rational := SaitoDegree.defined T D h x
  opposed := opposition T D h x

theorem cut (i : Fin (l+1)) : ∃m,(stalk T D h x).W m=weights T x i := by
  have a := SaitoDegree.chain T D h x
  cases i using Fin.cases with
  | zero => rw [a.first];exact a.bounded.first
  | succ j => exact ⟨_,a.exact_step j⟩

def Pointwise := ∀ i x,∃ f,Fiber T i x f
include h
theorem rigid (s : Pointwise T) : ∀i,Split T i := by
  intro i y
  let B := stalk T D h y
  obtain ⟨m,v⟩ := cut T D h y i
  have a : WeightRetractions.Split B (B.W m) := by
    change WeightRetractions.Split B ((stalk T D h y).W m)
    rw [v];exact s i y
  have b := WeightRetractions.verified.rigid B m a
  change ∃! f,WeightRetractions.Good B ((stalk T D h y).W m) f at b
  rwa [v] at b

theorem pointwise (s : Pointwise T) : BoundaryMixed.Both T D := both T D h (rigid T D h s)


end SharpPeriods.SaitoSplit
