module

public import PeriodPathIntegral.Exceptional
public import PeriodCycles.Simplex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Changing from barycentric coordinates to real interval measure
-/

noncomputable section

namespace SharpPeriods.PathIntegral

open Set Function MeasureTheory Filter PathCocycles
open scoped Topology
set_option autoImplicit false

open SharpLN.LN Cycles Volumes
def axis : ℝ →L[ℝ] RealSpace 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ

@[simp] theorem axis_apply (x : ℝ) (i : Fin 1) : axis x i=x := rfl
theorem frame_one : axis 1=frame 1 0 := by
  ext i
  simp [frame,Pi.basisFun_apply,Subsingleton.elim i 0]

theorem interval : axis ⁻¹' simplex 1=Icc 0 1 := by
  ext x
  simp [simplex]

abbrev equiv := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
theorem preserving : MeasurePreserving equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).symm _

theorem integrable {E : Type} [NormedAddCommGroup E] {u : RealSpace 1 → E}
    (h : IntegrableOn u (simplex 1)) : IntervalIntegrable (u ∘ axis) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one,← interval]
  exact (preserving.integrableOn_comp_preimage equiv.measurableEmbedding).mpr h

theorem integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : RealSpace 1 → E) :
    (∫ t in (0:ℝ)..1,u (axis t))=∫ x in simplex 1,u x := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,← interval]
  exact (preserving.restrict_preimage (compact_simplex 1).measurableSet).integral_comp equiv.measurableEmbedding u

theorem neighborhood {x : ℝ} (h : x∈Ioo 0 1) : simplex 1 ∈ 𝓝 (axis x) := by
  have t := (continuous_apply (0 : Fin 1)).continuousAt (x:=axis x) (Icc_mem_nhds h.1 h.2)
  filter_upwards [t] with y hy
  have e : y=axis (y 0) := first_injective rfl
  rw [e]
  exact (show y 0∈axis ⁻¹' simplex 1 from interval.symm ▸ hy)


end SharpPeriods.PathIntegral
