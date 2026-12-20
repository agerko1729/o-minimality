module

public import PeriodCurveWeights.Generation

@[expose] public section

/-!
# It suffices to span the absolute image modulo intrinsic weight zero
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

variable (A:Site)
theorem image_condition : defect A=0 ↔ (strip A).range≤W (absolute A) 0⊔(known A).map (strip A) := by
  constructor
  · intro h;rw [show known A=⊤ from (CurveComparisons.known maximal A h).1,Submodule.map_top];exact le_sup_right
  intro h
  apply (criterion A).mpr
  apply top_unique
  intro v _
  obtain ⟨w,c,_,⟨x,m,rfl⟩,e⟩ := Submodule.mem_sup.mp (h (LinearMap.mem_range_self _ v))
  have k : v-x∈W A 0 := by
    rw [relative A 0 le_rfl]
    change strip A (v-x)∈W (absolute A) 0
    rwa [map_sub,←e,add_sub_cancel_right]
  exact Submodule.mem_sup.mpr ⟨v-x,k,x,m,sub_add_cancel v x⟩

theorem punctual (h:(strip A).range≤W (absolute A) 0) : defect A=0 ∧ W A 0=⊤ ∧ F A 1=⊥ := by
  have r := (image_condition A).mpr (h.trans le_sup_left)
  have w : W A 0=⊤ := by
    rw [relative A 0 le_rfl]
    exact top_unique (fun v _ => h (LinearMap.mem_range_self _ v))
  have t : W A 1=⊤ := top_unique (w.ge.trans ((CurvePullbacks.filtered A).1 zero_le_one))
  refine ⟨r,w,?_⟩
  rw [defect,w,t] at r
  unfold KashiwaraNumbers.dim at r
  have : Module.finrank ℂ (F A 1)=0 := by omega
  exact Submodule.finrank_eq_zero.mp this


end SharpPeriods.CurveWeights
