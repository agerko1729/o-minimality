module

public import PeriodSlots.Rational

@[expose] public section

/-!
# The exact sign degree for rational coefficient slots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

open scoped Classical

variable {a b n d : ℕ}

theorem budget_insert (p : RPoly n) (s : Finset (RPoly n)) :
    testBudget (insert p s) ≤ 1+p.totalDegree + testBudget s := by
  by_cases h : p ∈ s
  · rw [Finset.insert_eq_of_mem h]
    omega
  · simp only [testBudget,Finset.sum_insert h]
    exact le_of_eq (Nat.add_left_comm ..)

theorem budget_image {ι : Type*} (s : Finset (RPoly n)) (I : Finset ι) (p : ι → RPoly n)
    (d : ι → ℕ) (h : ∀ i, (p i).totalDegree ≤ d i) :
    testBudget (s ∪ I.image p) ≤ testBudget s + ∑ i ∈ I, (1+d i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.image_insert,Finset.union_insert,Finset.sum_insert hi]
    have hh := budget_insert (p i) (s ∪ I.image p)
    have := h i
    omega

namespace Map

variable (M : Map b a) (s : Finset (RPoly b))

theorem condition_degree (hm : M.degrees d) (i : Fin a × Bool) : (M.condition i).totalDegree ≤ d+1 := by
  have hp := (lift_degree a (M.num i.1)).trans (hm i.1).1
  have hq := (lift_degree a (M.den i.1)).trans (hm i.1).2
  unfold condition
  split
  · refine (totalDegree_sub ..).trans (max_le ?_ (by omega))
    exact (totalDegree_mul ..).trans (by simp only [totalDegree_X]; omega)
  · omega

/-- Repeated polynomials cost no extra degree. The initial one in
the paper's D is already included in the domain budget. -/
theorem budget (hm : M.degrees d) :
    testBudget (M.tests s) ≤ testBudget s + 2*a*(d+2) := by
  have hh : testBudget (s.image (lift a)) ≤ testBudget s := by
    simpa only [Finset.empty_union,testBudget,Finset.sum_empty,add_zero] using
      budget_image ∅ s (lift a) (fun p => p.totalDegree) (lift_degree a)
  have hc := budget_image (s.image (lift a)) Finset.univ M.condition (fun _ => d+1) (M.condition_degree hm)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_id] at hc
  rw [show 1 + (d+1) = d+2 by omega,Nat.mul_comm a 2] at hc
  exact hc.trans (Nat.add_le_add_right hh _)

end Map

end SharpPeriods.Slots
