module

public import PeriodCech.Column
public import PeriodCycles.Criterion

@[expose] public section

/-!
# The augmentation to small relative singular chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m n : ℕ} {U : Cover X m} {A : Set X}
  {D : Diagram.System (shape m)} (T : U.Atlas A D)

/-- Augmentation of the total complex to singular chains of the pair.
In simplex dimension n only the first column contributes. -/
def augment (n : ℕ) : D.Layer n →ₗ[ℂ] Chain X n where
  toFun z := ∑ i : Fin m, T.column (single i) n (z (single i))
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

theorem augment_eq (z : D.Layer n) (σ : Simp X n) : T.augment n z σ = total (T.read z σ) := by
  change (∑ i, T.column (single i) n (z (single i))) σ = _
  rw [Finsupp.finsetSum_apply]; rfl

theorem augment_small (z : D.Layer n) : T.augment n z ∈ supports (U.small n) := by
  change ∑ i, T.column (single i) n (z (single i)) ∈ supports (U.small n)
  refine Submodule.sum_mem _ (fun i _ => ?_)
  have h := T.column_within (single i) (z (single i))
  rw [U.intersection_single] at h
  exact fun _ hσ => ⟨i,h hσ⟩

theorem augment_horiz (z : D.Layer n) :
    T.augment n (D.horiz n z) ∈ supports (within A n) := by
  intro σ hσ
  by_contra h
  have hz := (T.outside z h).total_matrix
  rw [← T.read_horiz,← T.augment_eq] at hz
  exact Finsupp.mem_support_iff.mp hσ hz

theorem augment_vert (z : D.Layer (n+1)) :
    T.augment n (D.vert n z) = boundary X n (T.augment (n+1) z) := by
  change (∑ i : Fin m, T.column (single i) n (D.vert n z (single i))) = boundary X n (∑ i : Fin m, _)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi : (shape m).sign (single i) = 1 := by simp [Diagram.Shape.sign]
  rw [D.vert_apply,hi,one_smul]
  exact (boundary_mapping _ _).symm

theorem augment_diff (x : D.Total) (n : ℕ) :
    T.augment n (D.diff x n) - boundary X n (T.augment (n+1) (x (n+1))) ∈ supports (within A n) := by
  rw [D.diff_apply,map_add,T.augment_vert,add_sub_cancel_left]
  exact T.augment_horiz _

theorem augment_cycle {x : D.Total} (h : x ∈ D.cycles n) : IsCycle A n (T.augment n (x n)) := by
  cases n with
  | zero => trivial
  | succ n =>
    have hh := T.augment_diff x n
    rw [show D.diff x = 0 from h.2,Pi.zero_apply,map_zero,zero_sub] at hh
    exact neg_mem_iff.mp hh

theorem augment_boundary (x : D.Total) (n : ℕ) : residue A n (T.augment n (D.diff x n)) = 0 :=
  (residue_eq_zero_iff _).mpr ⟨_,T.augment_diff _ _⟩

end Cover.Atlas
end SharpPeriods.Cech
