module

public import PeriodCurveWeights.Products
public import PeriodCurveWeights.Restriction

@[expose] public section

/-!
# Absolute and relative comparison in degree one
-/

noncomputable section

namespace SharpPeriods.CurveWeights

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveComparisons (Site curve Agrees Sends)
open DeligneClosedSupports (complex)
open MixedSubobjects (ofMixed)
open CurveClosures (Narrow)
open CurveDetection (sub map)
open DeligneGeometry (Mixed)
open CurvePullbacks (Test step flag W F defect maximal arrow mixed)
open DeligneClosedSupports (Algebraic)

structure Claims : Prop where
  inverse : ∀A k,0≤k → W A k=(W (absolute A) k).comap (strip A)
  numerical : ∀A,defect A=0 ↔ (strip A).range≤W (absolute A) 0⊔(known A).map (strip A)
  punctual : ∀A,(strip A).range≤W (absolute A) 0 → defect A=0 ∧ W A 0=⊤ ∧ F A 1=⊥
  stable : ∀A B,Complete A → Complete B → Complete (CurveProducts.multiply A B)
  arbitrary : ∀A,Generated A → ∃!Z,Agrees (curve 1) A Z

theorem verified : Claims :=
  ⟨relative,image_condition,punctual,products,fun A v => (CurvePullbacks.criterion A).2.mpr (finite A v).2.1⟩


end SharpPeriods.CurveWeights
