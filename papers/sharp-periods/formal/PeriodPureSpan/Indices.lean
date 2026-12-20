module

public import PeriodAlgebraicBundleCech.Class

@[expose] public section

/-! # The three absolute indices and the Čech signs for a two-open cover -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSpan
open Cech AlgebraicPairs AlgebraicBundleCech AlgebraicBundleDiagram DeRham
abbrev I := Index 2

def west : I := index {1} ⟨1,by simp,by decide⟩
def east : I := index {2} ⟨2,by simp,by decide⟩
def joint : I := index {1,2} ⟨1,by simp,by decide⟩

@[simp] theorem set_w : setAt west = {1} := setAt_index _ _
@[simp] theorem set_e : setAt east = {2} := setAt_index _ _
@[simp] theorem set_j : setAt joint = {1,2} := setAt_index _ _
@[simp] theorem degree_w : level west = 0 := by simp [level]
@[simp] theorem degree_e : level east = 0 := by simp [level]
@[simp] theorem degree_j : level joint = 1 := by simp [level]

theorem we : west ≠ east := fun e => by have := congrArg setAt e; simp at this
theorem wj : west ≠ joint := fun e => by have := congrArg level e; simp at this
theorem ej : east ≠ joint := fun e => by have := congrArg level e; simp at this

theorem wj_le : Le west joint := by simp [Le]
theorem ej_le : Le east joint := by simp [Le]

theorem indices (i : I) : i = west ∨ i = east ∨ i = joint ∨ Schemes.relative i := by
  by_cases a : 0 ∈ setAt i
  · exact Or.inr (Or.inr (Or.inr a))
  by_cases b : 1 ∈ setAt i <;> by_cases c : 2 ∈ setAt i
  · right;right;left; apply setAt_injective; ext j; fin_cases j <;> simp [a,b,c]
  · left; apply setAt_injective; ext j; fin_cases j <;> simp [a,b,c]
  · right;left; apply setAt_injective; ext j; fin_cases j <;> simp [a,b,c]
  obtain ⟨j,hj,_⟩ := active i
  fin_cases j
  · exact (a hj).elim
  · exact (b hj).elim
  exact (c hj).elim

theorem source {i : I} (h : Adj i joint) : i = west ∨ i = east := by
  rcases indices i with e | e | rfl | e
  · exact Or.inl e
  · exact Or.inr e
  · have := h.order; omega
  have t : 0 ∈ setAt joint := h.subset e
  simp at t

theorem sign_w : coefficient west joint = -1 := by
  rw [coefficient_eq (a:=2) (by simp) (by simp [Finset.pair_comm])]
  simp [Cube.parity,Cube.swapSign]

theorem sign_e : coefficient east joint = 1 := by
  rw [coefficient_eq (a:=1) (by simp) (by simp)]
  simp [Cube.parity,Cube.swapSign]

end SharpPeriods.PureSpan
