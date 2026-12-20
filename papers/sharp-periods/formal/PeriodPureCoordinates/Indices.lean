module

public import PeriodFormalComparison.Labels
public import PeriodSchemes

@[expose] public section

/-! # Unmarked indices and orientations on the actual affine cover. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCoordinates
open Cech AlgebraicPairs FormalComparison.Pair
variable {m : ℕ}

abbrev first (S : Face m) : FormalComparison.Pair.Vertex m := ⟨0,S⟩
abbrev chart (S : Face m) := node (first S)
theorem unmarked (S : Face m) : ¬Schemes.relative (chart S) := by
  simp [first,chart,Schemes.relative,FormalComparison.Pair.mem_zero]

theorem names (S : Face m) : Schemes.names (chart S) = S.val := by
  ext i
  simp only [Schemes.names,Finset.mem_filter,Finset.mem_univ,true_and,chart,slots_node,mem_next]

theorem charts : Injective (chart (m:=m)) := fun _ _ h =>
  congrArg (fun t : FormalComparison.Pair.Vertex m => t.2) (FormalComparison.Pair.injective h)

theorem all (i : Index m) : (∃S,chart S=i) ∨ Schemes.relative i := by
  obtain ⟨⟨a,s⟩,rfl⟩ := FormalComparison.Pair.surjective i
  fin_cases a
  · exact Or.inl ⟨s,rfl⟩
  right
  simp [Schemes.relative,FormalComparison.Pair.mem_zero]

theorem degree (S : Face m) : level (chart S) = ((Koszul.index (Fin m)).degree S).val := by
  unfold level chart
  rw [slots_node]
  simp [slots,Finset.card_image_of_injective _ (Fin.succ_injective m),Koszul.index]

theorem order (S T : Face m) : Le (chart S) (chart T) ↔ S ≤ T := by
  rw [chart,chart,FormalComparison.Pair.order]
  exact ⟨And.right,fun e => ⟨le_rfl,e⟩⟩

theorem signs (S T : Face m) :
    coefficient (chart S) (chart T) = ((Koszul.index (Fin m)).sign T S : ℂ) := by
  have e := FormalComparison.Pair.sign (first S) (first T)
  change (Filtered.coefficient Filtered.arrow (Koszul.index (Fin m)) (first T) (first S) : ℂ) *
    orientation (first S) = orientation (first T) * coefficient (chart S) (chart T) at e
  simpa [first,Filtered.coefficient,Filtered.vertical,Filtered.horizontal,Filtered.no_loop,orientation] using e.symm

theorem sum {V : Type} [AddCommMonoid V] (x : Index m → V)
    (z : ∀i,Schemes.relative i → x i=0) : ∑i,x i = ∑S,x (chart S) := by
  rw [←Finset.sum_image charts.injOn]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ h => ?_
  rcases all j with ⟨S,rfl⟩ | e
  · exact (h (Finset.mem_image_of_mem _ (Finset.mem_univ S))).elim
  exact z j e
end SharpPeriods.PureCoordinates
