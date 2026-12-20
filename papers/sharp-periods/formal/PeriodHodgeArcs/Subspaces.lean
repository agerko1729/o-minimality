module

public import PeriodHodgeArcs.Algebraic

@[expose] public section

/-!
# Testing a Hodge subspace on punctured discs in local algebraic coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open AlgebraicBundle GeometricPeriods HodgeFlags MixedInverseImage PerversePeriods
open scoped AffineRings
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}

def ChartTest {M : S.left.Modules} {H : Fibers M} {C : Chart M} {r : ℕ} (B : HodgeFlags.Frame H C r) :=
  HodgeCoordinates.Holomorphic B.coordinates C.t ∧ HolomorphicExtension B.coordinates

theorem chart {M : S.left.Modules} {H : Fibers M} {C : Chart M} {r : ℕ} (B : HodgeFlags.Frame H C r) :
    ChartTest B ↔ B.DefinableHolomorphic := by
  have hn : HodgeCurves.Nonzero B.coordinates := fun x =>
    pivot (HodgeBundles.Map.Frame.basis _ C.basis (Op.mem C.U x)) _ (B.independent _ _)
  exact and_congr_right fun h => (algebraic _ C.coordinates (RationalMorphism.storage C) h hn).2.symm

variable (D : Image P) (W : HodgeWeights.Flag P)

def Test := ∀ x : Schemes.Point S,∃ (C : Chart D.M) (r : ℕ) (B : HodgeFlags.Frame (HodgeWeights.fibers D W) C r),
  x ∈ Op.locus C.U ∧ ChartTest B

theorem step : Test D W ↔ HodgeFlags.Step D W := by
  simp only [Test,HodgeFlags.Step,HodgeFlags.DefinableHolomorphic,chart]

theorem subbundle : Test D W ↔ ∃ Y,HodgeWeights.Realizes D W Y :=
  (step D W).trans (HodgeFlags.criterion D W)

end SharpPeriods.HodgeArcs
