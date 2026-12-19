module

public import PeriodCech.Index

@[expose] public section

/-!
# Faces and signs in the Čech diagram of a pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Diagram Cube

variable {m : ℕ}

def coefficient (i j : Index m) := ∑ a : Vertex m,
  if a ∉ setAt i ∧ setAt j = insert a (setAt i) then parity (setAt i) a else 0

theorem coefficient_zero {i j : Index m} (h : ¬ Adj i j) : coefficient i j = 0 := by
  refine Finset.sum_eq_zero (fun a _ => ?_)
  exact ite_eq_right (fun ha => h ⟨a,ha⟩)

theorem coefficient_eq {i j : Index m} {a : Vertex m} (h : a ∉ setAt i) (he : setAt j = insert a (setAt i)) :
    coefficient i j = parity (setAt i) a := by
  unfold coefficient
  rw [Finset.sum_eq_single a]
  · exact ite_eq_left ⟨h,he⟩
  · intro b _ hb
    refine ite_eq_right (fun he' => ?_)
    have ha : a ∈ insert b (setAt i) := by rw [← he'.2,he]; simp
    exact hb ((Finset.mem_insert.mp ha).resolve_right h).symm
  simp

/-- The ordered intersections, including the cone on the restriction
to the relative subspace. The arrow deleting vertex zero has sign +1. -/
abbrev shape (m : ℕ) : Shape where
  count := Fintype.card (Sets m)
  level := level
  edges i j := if Adj i j then 1 else 0
  weight i j _ := coefficient i j
  order i j e := by
    apply Adj.order
    by_contra h
    have := e.isLt
    simp [h] at this

theorem adj {i j : Index m} (e : (shape m).Edge i j) : Adj i j := by
  by_contra h
  have := e.isLt
  simp [shape,h] at this

theorem weight_sum (i j : Index m) : ∑ e, (shape m).weight i j e = coefficient i j := by
  change ∑ _ : Fin (if Adj i j then 1 else 0), coefficient i j = coefficient i j
  by_cases h : Adj i j
  · simp [h]
  simp [h,coefficient_zero h]

theorem cone_weight {i j : Index m} (h : 0 ∉ setAt i) (he : setAt j = insert 0 (setAt i)) :
    coefficient i j = 1 := by
  rw [coefficient_eq h he]
  simp [parity,swapSign]
end SharpPeriods.Cech
