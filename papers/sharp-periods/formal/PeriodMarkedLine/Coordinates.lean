module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import PeriodMarkedLine.Basis

@[expose] public section

/-!
# The basis of relative constants and logarithmic forms
-/

noncomputable section

namespace SharpPeriods.MarkedLine

open Set Function CategoryTheory
set_option autoImplicit false

variable {n m : ℕ} (a : Fin n → ℂ) (b : Fin (m+1) → ℂ)

open PathCocycles (Arc)
open PuncturePeriods (Radius turn pole)
variable {a b} (h : Distinct a b)
open Module

/-- The ordering puts the constants on the relative node first. -/
def forms : Index n m → V a b := Sum.elim (eta h) (omega h)

theorem rank (h : Distinct a b) : finrank ℂ (V a b)=m+n := by
  rw [finrank_eq_card_basis (cuts h).betti.dualBasis]
  simp [Index]

theorem spanning : ⊤ ≤ Submodule.span ℂ (range (forms h)) := by
  let U := Submodule.span ℂ (range (forms h))
  have e (j : Fin m) : eta h j∈U := Submodule.subset_span ⟨.inl j,rfl⟩
  have v (i : Fin n) : omega h i∈U := Submodule.subset_span ⟨.inr i,rfl⟩
  let s := cuts h
  refine (s.betti.dualBasis.span_eq).ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  rw [s.dual_eq]
  cases i with
  | inl j => exact e j
  | inr k => exact U.smul_mem _ (U.sub_mem (v k) (U.sum_mem fun j _ => U.smul_mem _ (e j)))

def basis : Basis (Index n m) ℂ (V a b) :=
  Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank (spanning h)
    (finrank_eq_card_basis (cuts h).betti.dualBasis).symm) (spanning h)

@[simp] theorem basis_apply (i : Index n m) : basis h i=forms h i := Basis.mk_apply _ _ _


end SharpPeriods.MarkedLine
