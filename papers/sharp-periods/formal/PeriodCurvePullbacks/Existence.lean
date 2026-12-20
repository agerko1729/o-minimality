module

public import PeriodCurvePullbacks.Rank

@[expose] public section

/-!
# Necessary and sufficient equality for a unique compatible mixed Hodge structure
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

theorem criterion : 0≤defect A ∧ ((∃!Z,Agrees (curve 1) A Z) ↔ defect A=0) := by
  obtain ⟨Z,s,h⟩ := decisive A
  let f := test A Z s
  have u := number A h
  refine ⟨u.1,fun ⟨_,v,_⟩ => u.2.mp (MixedSubobjects.mixed (v.2 f)).range,fun w => ?_⟩
  have r := complete_injective A h
  obtain ⟨X,t,_⟩ := (SaitoPresentations.sub (A.closed.full 1) (f.2.rational 1) r).mp (u.2.mpr w)
  have j (g:Test A) (b:Bool) (i:ℤ) : step X b i≤via g b i := by
    rw [faithful t r]
    exact (h b i).symm.le.trans (iInf_le _ g)
  have m : Sends (curve 1) A X := fun g => ⟨g.2.rational 1,j g true,j g false⟩
  obtain ⟨e,_,_,l⟩ := CurveComparisons.from_tests (CurveDetection.detected A) m
  exact ⟨X,⟨l,m⟩,fun _ p => e _ p.2⟩

def structureOf (h:defect A=0) := ((criterion A).2.mpr h).choose
theorem agrees (h:defect A=0) : Agrees (curve 1) A (structureOf A h) := ((criterion A).2.mpr h).choose_spec.1

theorem identifies {Y:A.Data 1}(u:Sends (curve 1) A Y) :
    Y.W=W A ∧ Y.F=F A ∧ ∃h:defect A=0,Y=structureOf A h := by
  obtain ⟨p,_,_,q⟩ := CurveComparisons.from_tests (CurveDetection.detected A) u
  have s := (criterion A).2.mp ⟨Y,⟨q,u⟩,fun _ e => p _ e.2⟩
  exact ⟨funext (forced u true),funext (forced u false),s,(p _ (agrees A s).2).symm⟩


end SharpPeriods.CurvePullbacks
