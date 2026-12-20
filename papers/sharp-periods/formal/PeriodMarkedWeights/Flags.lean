module

public import PeriodMarkedWeights.Spans

@[expose] public section

/-!
# Every logarithmic graph complements the subspace from the marks
-/

noncomputable section

namespace SharpPeriods.MarkedWeights

open Set Function CategoryTheory Filter MarkedLine MarkedMotion
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m) (x : S)


def graph (A : ArrayLog n m) := Submodule.span ℂ (range (fun i => F.frame x A (.inr i)))

@[simp] theorem graph_zero : graph F x 0=top F x := by simp [graph]

theorem complement (A : ArrayLog n m) : IsCompl (bottom F x) (graph F x A) := by
  have h := linearIndependent_sum.mp (F.frame x A).linearIndependent
  have l : (F.frame x A) ∘ Sum.inl=eta (F.distinct x) := funext (F.frame_left x A)
  rw [l] at h
  refine ⟨h.2.2,codisjoint_iff.mpr (top_unique ?_)⟩
  rw [← (F.frame x A).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j|i,rfl⟩
  · rw [Family.frame_left]
    exact (le_sup_left : bottom F x ≤ _) (Submodule.subset_span (mem_range_self j))
  exact (le_sup_right : graph F x A ≤ _) (Submodule.subset_span (mem_range_self i))

theorem image {y : S} (γ : Path x y) (A : ArrayLog n m) :
    (graph F x A).map (F.move γ).toLinearMap=graph F y (F.period γ+A) := by
  rw [graph,Submodule.map_span,← Set.range_comp]
  exact congrArg (fun f => Submodule.span ℂ (range f))
    (funext (fun i => F.translated A γ (.inr i)))

theorem unique_graph {A B : ArrayLog n m} (h : graph F x A=graph F x B) : A=B := by
  funext i j
  have a : F.frame x A (.inr i)∈graph F x B := h ▸ Submodule.subset_span (mem_range_self i)
  have b : F.frame x B (.inr i)∈graph F x B := Submodule.subset_span (mem_range_self i)
  have u := (graph F x B).sub_mem b a
  rw [Family.frame_right,Family.frame_right,sub_sub_sub_cancel_left,← shift_sub] at u
  have v := Submodule.disjoint_def.mp (complement F x B).disjoint _ (shift_mem F x (A i-B i)) u
  have z := shift_ray F x (A i-B i) (cuts (F.distinct x)) j
  rw [v,LinearMap.zero_apply] at z
  exact sub_eq_zero.mp z.symm


end SharpPeriods.MarkedWeights
