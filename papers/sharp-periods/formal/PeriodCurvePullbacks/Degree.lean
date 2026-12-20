module

public import PeriodCurvePullbacks.Single

@[expose] public section

/-!
# Computing the weighted sum of the three jumps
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

open FiltrationDegree (delta)
theorem three (f:ℤ→ℤ) (b:∀k,k<0 → f k=0) (t:∀k,2≤k → f k=f 2) :
    FiltrationDegree.degree f=2*f 2-f 1-f 0 := by
  unfold FiltrationDegree.degree
  rw [FiltrationDegree.collapse {1,2} (by
    intro k h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    by_cases a:k=0
    · rw [a,zero_mul]
    unfold delta
    by_cases v:k<0
    · rw [b k v,b (k-1) (by omega),sub_self,mul_zero]
    rw [t k (by omega),t (k-1) (by omega),sub_self,mul_zero])]
  norm_num [delta]
  omega

theorem two (f:ℤ→ℤ) (b:∀k,k< -1 → f k=0) (t:∀k,0≤k → f k=f 0) :
    FiltrationDegree.degree f= -f (-1) := by
  unfold FiltrationDegree.degree
  rw [FiltrationDegree.collapse {-1} (by
    intro k h
    simp only [Finset.mem_singleton] at h
    by_cases a:k=0
    · rw [a,zero_mul]
    unfold delta
    by_cases v:k< -1
    · rw [b k v,b (k-1) (by omega),sub_self,mul_zero]
    rw [t k (by omega),t (k-1) (by omega),sub_self,mul_zero])]
  norm_num [delta,b (-2) (by omega)]


end SharpPeriods.CurvePullbacks
