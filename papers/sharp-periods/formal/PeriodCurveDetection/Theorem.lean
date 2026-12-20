module

public import PeriodCurveDetection.Universal

@[expose] public section

/-!
# A universal degree-one detection theorem
-/

noncomputable section

namespace SharpPeriods.CurveDetection

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveClosures (Narrow)
open Cycles.Chains

open scoped AffineRings

open CurveComparisons (Site curve Detected Spanned Agrees Images)
structure Claims : Prop where
  one : ∀A:Site,∃Z:Closeds A.X.left,Small (source Z) ∧ Injective ((map A Z).betti 1)
  detects : ∀A:Site,Detected (curve 1) A
  generated : ∀A:Site,Spanned (curve 1) A → ∃!Z,Agrees (curve 1) A Z
  comparison : ∀A:Site,(∃!Z,Agrees (curve 1) A Z) ↔ Images (curve 1) A

theorem verified : Claims :=
  ⟨detects,detected,fun A s => CurveComparisons.canonical ⟨s,detected A⟩,
    fun A => CurveComparisons.criterion (detected A)⟩


end SharpPeriods.CurveDetection
