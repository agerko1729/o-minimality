module

public import PeriodWeylExtension.Normal
public import PeriodAlgebraicBundleShear.Delta

@[expose] public section

/-!
# Polynomial extension and a closed coordinate embedding preserve the integral criterion
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylExtension

open SpecializationCenter AlgebraicBundleGrowth

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
variable (delta : Bool)

open MvPolynomial AlgebraicBundleShear

theorem lift_relation (h : Criterion P) (e : Fin (n+2) → Symbol (n+1))
    (j : Fin (n+1) → Fin (n+2)) (hj : Injective j)
    (d : Fin (n+1) → Symbol n) (he : ∀ i, e (j i) = tail (d i)) :
    Delta.Dependent (extend P delta) e := by
  obtain ⟨s,k,hs,hk,ht⟩ := h d
  refine ⟨rename j s.poly,k,fun hz => hs (rename_injective j hj (hz.trans (map_zero _).symm)),?_,?_⟩
  · rw [rename_eq_aeval]
    apply Conic.homogeneous _ hk
    intro i
    have ht := isWeightedHomogeneous_X K (weight ∘ e) (j i)
    change IsWeightedHomogeneous _ _ (weight (e (j i))) at ht
    rw [he,tail_weight] at ht
    exact ht
  · have ha : e ∘ j = tail ∘ d := funext he
    rw [rename_rename,ha,← rename_rename,← Expr.poly_rename,← Expr.poly_rename,mem_ideal]
    exact vanishes_tail delta ht

theorem criterion (h : Criterion P) : Criterion (extend P delta) := by
  apply (criterion_iff _).mpr
  intro e
  by_cases he : Injective e
  swap
  · exact Delta.repeated _ e he
  by_cases hn : ∃ i, e i = normal delta
  · obtain ⟨i,hi⟩ := hn
    refine ⟨X i,weight (e i),X_ne_zero _,isWeightedHomogeneous_X K _ _,?_⟩
    rw [rename_X,hi]
    exact (mem_ideal _ (.X _)).mpr (vanishes_normal P delta)
  obtain ⟨a,ha⟩ : ∃ a, ∀ b, e b = extra delta → b = a := by
    by_cases hx : ∃ i, e i = extra delta
    · obtain ⟨a,ha⟩ := hx
      exact ⟨a,fun _ hb => he (hb.trans ha.symm)⟩
    · exact ⟨0,fun b hb => (hx ⟨b,hb⟩).elim⟩
  have hex (i) : ∃ j, e (a.succAbove i) = tail j := by
    rcases cases_symbol delta (e (a.succAbove i)) with hp | hp | hp
    · exact (hn ⟨_,hp⟩).elim
    · exact (a.succAbove_ne i (ha _ hp)).elim
    · exact hp
  choose d hd using hex
  exact lift_relation P delta h e a.succAbove Fin.succAbove_right_injective d hd

structure Claims : Prop where
  extend : ∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M] (n : ℕ)
    (P : Weyl K n M) (delta : Bool), Criterion P → Criterion (WeylExtension.extend P delta)

theorem verified : Claims := ⟨fun _ _ _ _ _ _ => criterion⟩

end SharpPeriods.WeylExtension
