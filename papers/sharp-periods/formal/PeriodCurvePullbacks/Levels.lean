module

public import PeriodCurvePullbacks.Refinement

@[expose] public section

/-!
# Only three nontrivial steps are possible on the detecting curves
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
def Complete (f:Test A) := ∀b i,flag A b i=via f b i

def finiteIndex (j:ℤ) := min 2 (max (-1) j)

theorem clipped (f:Test A) (b:Bool) (j:ℤ) : via f b (finiteIndex j)=via f b j := by
  have h (k) := DeligneCurveFlags.one (DeligneCurveDimension.curves f.1.prop) f.1.val.closed k
  unfold via
  congr 1
  by_cases r:j < -1
  · have e : finiteIndex j= -1 := by unfold finiteIndex;omega
    rw [e];cases b
    · exact ((h _).2.2.1 (by omega)).trans ((h _).2.2.1 (by omega)).symm
    exact ((h _).1 (by omega)).trans ((h _).1 (by omega)).symm
  by_cases u:2<j
  · have e : finiteIndex j=2 := by unfold finiteIndex;omega
    rw [e];cases b
    · exact ((h _).2.2.2 (by omega)).trans ((h _).2.2.2 (by omega)).symm
    exact ((h _).2.1 (by omega)).trans ((h _).2.1 (by omega)).symm
  rw [show finiteIndex j=j by unfold finiteIndex;omega]

theorem bottom (f:Test A) : via f true (-1)=(arrow f).ker := by
  have w : step (mixed f) true (-1)=⊥ :=
    (DeligneCurveFlags.one (DeligneCurveDimension.curves f.1.prop) f.1.val.closed _).1 (by omega)
  rw [via,w];rfl

theorem complete_injective {f:Test A} (t:Complete A f) : Injective (arrow f) := by
  apply LinearMap.ker_eq_bot.mp
  rw [←bottom A f,←t,flag]
  simp_rw [bottom]
  exact CurveDetection.detected A


end SharpPeriods.CurvePullbacks
