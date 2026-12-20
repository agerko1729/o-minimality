module

public import PeriodRelativeBettiBaseChange.Diagonal
public import PeriodRelativeBettiBaseChange.Higher
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# Proper maps of analytic point spaces remain proper under arbitrary base change
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes Set Topology Filter
open scoped Schemes Topology

variable {X S T : Space} (p : X ⟶ S) (u : T ⟶ S)

theorem proper_pull (hp : IsProperMap (along p)) : IsProperMap (along (pr₂ p u)) := by
  let f := along (pr₁ p u)
  let g := along (pr₂ p u)
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_along _, fun U t ht => ?_⟩
  have eq : along p ∘ f = along u ∘ g := funext (square_apply p u)
  have h : Tendsto (along p) (Ultrafilter.map f U) (𝓝 (along u t)) := by
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    rw [eq]
    exact ((continuous_along u).tendsto _).comp ht
  obtain ⟨x,he,hx⟩ := hp.ultrafilter_le_nhds_of_tendsto h
  let y : matching p u := ⟨(x,t),he⟩
  let z := (pullHomeo p u).symm y
  have e : (pullHomeo p u) z = y := (pullHomeo p u).apply_symm_apply _
  refine ⟨z,congrArg (fun w => w.val.2) e,?_⟩
  change Tendsto id U (𝓝 z)
  apply (pullHomeo p u).isInducing.tendsto_nhds_iff.mpr
  rw [e]
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  exact (show Tendsto f U (𝓝 x) from hx).prodMk_nhds ht

theorem pull_t2 [T2Space (Point X)] [T2Space (Point T)] : T2Space (Point (Schemes.pull p u)) :=
  (pullHomeo p u).isEmbedding.t2Space

end SharpPeriods.RelativeBetti.BaseChange
