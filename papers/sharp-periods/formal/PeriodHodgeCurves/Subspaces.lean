module

public import PeriodHodgeCurves.Graphs

@[expose] public section

/-!
# Meromorphic extension of Plücker coordinates instead of global definability
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open AlgebraicBundle GeometricPeriods HodgeFlags MixedInverseImage PerversePeriods
open scoped AffineRings
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}

def ChartTest {M : S.left.Modules} {H : Fibers M} {C : Chart M} {r : ℕ} (B : HodgeFlags.Frame H C r) :=
  HodgeCoordinates.Holomorphic B.coordinates C.t ∧ ∃ T : RationalEtale.Table C.t, Extends B.coordinates T

theorem chart {M : S.left.Modules} {H : Fibers M} {C : Chart M} {r : ℕ} (B : HodgeFlags.Frame H C r) :
    ChartTest B ↔ B.DefinableHolomorphic := by
  have hn : Nonzero B.coordinates := fun x =>
    pivot (HodgeBundles.Map.Frame.basis _ C.basis (Op.mem C.U x)) _ (B.independent _ _)
  constructor
  · rintro ⟨h,T,u⟩
    exact ⟨h,(criterion B.coordinates C.coordinates (RationalMorphism.storage C) h hn T).2.mpr u⟩
  intro e
  obtain ⟨T⟩ := RationalEtale.table C.t (SpecializationModules.etale C.coordinates)
  exact ⟨e.1,T,extend _ e.2 e.1 T⟩

variable (D : Image P) (W : HodgeWeights.Flag P)

def Test := ∀ x : Schemes.Point S,∃ (C : Chart D.M) (r : ℕ) (B : HodgeFlags.Frame (HodgeWeights.fibers D W) C r),
  x ∈ Op.locus C.U ∧ ChartTest B

theorem step : Test D W ↔ HodgeFlags.Step D W := by
  simp only [Test,HodgeFlags.Step,HodgeFlags.DefinableHolomorphic,chart]

theorem subbundle : Test D W ↔ ∃ Y,HodgeWeights.Realizes D W Y :=
  (step D W).trans (HodgeFlags.criterion D W)

end SharpPeriods.HodgeCurves
