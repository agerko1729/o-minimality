module

public import PeriodSlots.Monomial

@[expose] public section

/-!
# The universal polynomial and its independent coefficient slots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

open scoped Classical

variable {h d L : ℕ} {R : Type*} [CommSemiring R]

def assemble (u : Powers h d → R) : MvPolynomial (Fin h) R :=
  ∑ m : Powers h d, monomial m.val (u m)

theorem assemble_coeff (u : Powers h d → R) (m : Powers h d) :
    (assemble u).coeff m.val = u m := by
  rw [assemble,coeff_sum,Finset.sum_eq_single m]
  · simp
  · intro i _ hi
    rw [coeff_monomial,ite_eq_right (fun h => hi (Subtype.ext h))]
  · simp

theorem assemble_eq (p : MvPolynomial (Fin h) R) (hp : p.totalDegree ≤ d) :
    assemble (fun m : Powers h d => p.coeff m.val) = p := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact assemble_coeff _ ⟨m,hm⟩
  have h0 : p.coeff m = 0 := by
    by_contra! hn
    exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hp)
  rw [h0,assemble,coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial,ite_eq_right (show i.val ≠ m from fun he => hm (he ▸ i.property))]

theorem assemble_eval (u : Powers h d → R) (x : Fin h → R) :
    eval x (assemble u) = ∑ m : Powers h d, u m * ∏ i : Fin h, x i ^ m.val i := by
  rw [assemble,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]

abbrev count (L h d : ℕ) := L * (h+d).choose h

def index (L h d : ℕ) : Fin L × Powers h d ≃ Fin (count L h d) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,powers_card])

def coefficients (p : Fin L → MvPolynomial (Fin h) R) (i : Fin (count L h d)) : R :=
  (p ((index L h d).symm i).1).coeff ((index L h d).symm i).2.val

def polynomial (c : Fin (count L h d) → R) (j : Fin L) :=
  assemble (fun m : Powers h d => c (index L h d (j,m)))

theorem polynomial_coefficients (p : Fin L → MvPolynomial (Fin h) R) (hp : ∀ j, (p j).totalDegree ≤ d) :
    polynomial (coefficients (d := d) p) = p := by
  funext j
  simp only [polynomial,coefficients,Equiv.symm_apply_apply]
  exact assemble_eq _ (hp j)

end SharpPeriods.Slots
