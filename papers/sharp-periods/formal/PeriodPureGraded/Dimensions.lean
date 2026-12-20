module

public import PeriodPureGraded.Comparison

@[expose] public section

/-! # Counting dimensions from ordinary Hodge cohomology -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureGraded
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
variable {C : System} {P : Grade C} (F : Filtration P) (k : ℕ) (p : ℤ)

attribute [local instance] stepsAdd stepsModule

def adjacent : next F k p ≃ₗ[ℂ] F.on k (p+1) :=
  Submodule.comapSubtypeEquivOfLe (F.mono k (by omega))

/-- Splitting off a graded piece is possible over a field.
The choice of complement here is used only for counting dimensions. -/
theorem split : Nonempty ((F.on k (p+1) × Piece F k p) ≃ₗ[ℂ] F.on k p) := by
  obtain ⟨U,h⟩ := (next F k p).exists_isCompl
  let e := (adjacent F k p).symm.prodCongr ((next F k p).quotientEquivOfIsCompl U h)
  exact ⟨e.trans ((next F k p).prodEquivOfIsCompl U h)⟩

theorem dimension [FiniteDimensional ℂ (P.H k)] :
    Module.finrank ℂ (F.on k p) = Module.finrank ℂ (Piece F k p) + Module.finrank ℂ (F.on k (p+1)) := by
  rw [← (adjacent F k p).finrank_eq]
  exact (next F k p).finrank_quotient_add_finrank.symm

end SharpPeriods.PureGraded
end

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureGraded
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration

open PureForms
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (S : Rings K G) (k n : ℕ)
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

variable (hs : (filtration S).Strict)
include hs

theorem from_rows (h : ∀ n,FiniteDimensional ℂ (Horizontal S k n)) :
    FiniteDimensional ℂ (S.H k) := by
  have e : ∀ m : ℕ, m ≤ k+1 → FiniteDimensional ℂ (F S k ((k+1-m:ℕ):ℤ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [separated _ _ (by omega)]
      infer_instance
    | succ m ih =>
      intro e
      let t := (k+1)-(m+1)
      have ht : (↑(k+1-m):ℤ) = (t:ℤ)+1 := by unfold t;omega
      have hv := ih (by omega)
      rw [ht] at hv
      have := h t
      have := (comparison S k t hs).symm.finiteDimensional
      have : FiniteDimensional ℂ ((filtration S).on k ((t:ℤ)+1)) := hv
      exact LinearEquiv.finiteDimensional (V := ↥((filtration S).on k ((t:ℤ)+1)) × Piece (filtration S) k t) (Classical.choice (split (filtration S) k t))
  have v := e (k+1) le_rfl
  rw [Nat.sub_self,exhaustive _ _ (by omega)] at v
  exact LinearEquiv.finiteDimensional (V := ↥(⊤ : Submodule ℂ (S.H k))) Submodule.topEquiv

variable [FiniteDimensional ℂ (S.H k)]

theorem contribution :
    Module.finrank ℂ (F S k n) = Module.finrank ℂ (Horizontal S k n) + Module.finrank ℂ (F S k ((n:ℤ)+1)) := by
  rw [←(comparison S k n hs).finrank_eq]
  exact dimension _ _ _

theorem total : Module.finrank ℂ (S.H k) = ∑ n ∈ Finset.range (k+1), Module.finrank ℂ (Horizontal S k n) := by
  have h : ∀ l : ℕ,Module.finrank ℂ (S.H k) =
      (∑ n ∈ Finset.range l,Module.finrank ℂ (Horizontal S k n)) + Module.finrank ℂ (F S k l) := by
    intro l; induction l with
    | zero => rw [exhaustive _ _ (by omega),finrank_top,Finset.range_zero,Finset.sum_empty,zero_add]
    | succ l ih =>
      rw [Finset.sum_range_succ,ih,contribution S k l hs,add_assoc,Int.natCast_add,Int.natCast_one]
  rw [h (k+1),separated _ _ (by omega),finrank_bot,add_zero]

end SharpPeriods.PureGraded
