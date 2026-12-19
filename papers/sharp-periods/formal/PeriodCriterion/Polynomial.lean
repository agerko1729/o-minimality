module

public import PeriodCriterion.Products
public import SharpLN.ArityCosts
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-!
# Absorbing an arbitrary real polynomial without a computability assumption
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Arity

theorem polynomial_bound (p : _root_.Polynomial ℝ) :
    ∃ e : ℕ, ∀ d : ℕ, p.eval (d : ℝ) ≤ ↑((d+2)^e : ℕ) := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q ih iq =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨f,hf⟩ := iq
    refine ⟨max e f + 1,fun d => ?_⟩
    rw [_root_.Polynomial.eval_add]
    refine (add_le_add (he d) (hf d)).trans ?_
    rw [← Nat.cast_add,Nat.cast_le]
    have h₁ := Nat.pow_le_pow_right (show 0 < d+2 by omega) (le_max_left e f)
    have h₂ := Nat.pow_le_pow_right (show 0 < d+2 by omega) (le_max_right e f)
    have h₃ := Nat.mul_le_mul_left ((d+2)^max e f) (show 2 ≤ d+2 by omega)
    rw [pow_succ]
    omega
  | monomial k a =>
    obtain ⟨u,hu⟩ := exists_nat_gt a
    refine ⟨u+k,fun d => ?_⟩
    rw [_root_.Polynomial.eval_monomial,pow_add,Nat.cast_mul]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact hu.le.trans (Nat.cast_le.mpr ((Nat.le_succ u).trans (index_le_power (by omega) u)))
    · rw [← Nat.cast_pow,Nat.cast_le]
      exact Nat.pow_le_pow_left (by omega) _

def PolynomialBound (C : Family) : Prop :=
  ∀ F, 0 < F → ∃ q : _root_.Polynomial ℝ,
    ∀ n m (P : Param n m) b r, Products C F P b r → b ≤ F → r ≤ F →
    ∀ d (p : Fin n → MvPolynomial (Fin m) ℝ), (∀ i, (p i).totalDegree ≤ d) →
      (Morse.regular P.box (fun x i => MvPolynomial.eval (P.map x) (p i)) 0).encard ≤
        (↑⌈q.eval (d : ℝ)⌉₊ : ℕ∞)

theorem PolynomialBound.power {C : Family} (h : PolynomialBound C) : ∃ e, ZeroBound C e := by
  classical
  choose q hq using fun F => h (F+1) (by omega)
  choose e he using fun F => polynomial_bound (q F)
  refine ⟨fun F => e (F-1),?_⟩
  rintro (_ | F) hF n m P b r hP hb hr d p hd
  · omega
  exact (hq F _ _ _ _ _ hP hb hr d p hd).trans (Nat.cast_le.mpr (Nat.ceil_le.mpr (he F d)))

end SharpPeriods.Criterion
