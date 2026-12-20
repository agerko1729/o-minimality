module

public import PeriodCurvePullbacks.Levels

@[expose] public section

/-!
# A single closed curve realizes the universal pullback flags
-/

noncomputable section

namespace SharpPeriods.CurvePullbacks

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

variable (A:Site)

theorem decisive : ∃Z:Closeds A.X.left,∃h:Small (source Z),Complete A (test A Z h) := by
  let I := Bool × ↥(Finset.Icc (-1:ℤ) 2)
  have r (i:I) : ∃n,∃f:Fin n → Test A,(⨅j,via (f j) i.1 i.2)=flag A i.1 i.2 :=
    CurveComparisons.extract (fun g:Test A => OrderDual.toDual (via g i.1 i.2))
  choose n f v using r
  obtain ⟨Z,h,s⟩ := together (fun p:Σi,Fin (n i) => f p.1 p.2)
  refine ⟨Z,h,fun b j => le_antisymm (iInf_le _ _) ?_⟩
  let i : I := ⟨b,finiteIndex j,Finset.mem_Icc.mpr (by unfold finiteIndex;omega)⟩
  have e : via (test A Z h) b (finiteIndex j)≤flag A b (finiteIndex j) := by
    change via _ _ _≤flag A i.1 i.2
    rw [←v i]
    exact le_iInf fun k => refines Z h (f i k) (s ⟨i,k⟩) _ _
  simpa only [flag,clipped] using e


end SharpPeriods.CurvePullbacks
