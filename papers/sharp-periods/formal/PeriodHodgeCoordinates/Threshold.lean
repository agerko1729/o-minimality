module

public import PeriodHodgeCoordinates.Generic

@[expose] public section

/-!
# Nonzero polynomials on iterated residual sets
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalFunctions
variable {n : ℕ}

theorem residual_eval {p : Polynomial ℂ} (h : p ≠ 0) : ∀ᶠ s in residual ℂ,p.eval s ≠ 0 := by
  have he := Polynomial.finite_setOfPred_isRoot h
  exact residual_of_dense_open he.isClosed.isOpen_compl (he.countable.dense_compl ℂ)

theorem principal_eval (n : ℕ) (p : Poly n) (h : p ≠ 0) : ∀ᶠ x in generic n,MvPolynomial.eval x p ≠ 0 := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := (RationalFunctions.dense h).nonempty
    change MvPolynomial.eval 0 p ≠ 0
    rwa [← Subsingleton.elim x 0]
  | succ n ih =>
    obtain ⟨x,hx⟩ := (RationalFunctions.dense h).nonempty
    have hv : sectionAt p (x 0) ≠ 0 := by
      intro he
      apply hx
      rw [← Fin.cons_self_tail x,ev,he,map_zero]
    apply succ.mpr
    filter_upwards [ih _ hv] with y hy
    let b := slice p (Fin.cons 0 y) (Fin.cons 1 0)
    have he (s) : b.eval s = MvPolynomial.eval (Fin.cons s y) p := by rw [show b = _ from rfl,slice_eval,first]
    have hb : b ≠ 0 := by
      intro hz
      apply hy
      rw [← ev,← he,hz,Polynomial.eval_zero]
    filter_upwards [residual_eval hb] with s hs
    rwa [← he]

def Fraction (f : V n → ℂ) := ∃ a b : Poly n,b ≠ 0 ∧ ∀ᶠ x in generic n,
  MvPolynomial.eval x b * f x = MvPolynomial.eval x a

theorem extends_line {f : ℂ → ℂ} {p q a b : Polynomial ℂ} (hb : b ≠ 0)
    (h : ∀ z,b.eval z * f z = a.eval z) (hq : ∀ s : ℕ,q.eval (s : ℂ) * f s = p.eval (s : ℂ)) :
    ∀ᶠ z in residual ℂ,q.eval z * f z = p.eval z := by
  have he : q * a = p * b := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨s,rfl⟩
    simp only [mem_ofPred_eq,Polynomial.eval_mul]
    rw [← h,← hq]
    ring
  filter_upwards [residual_eval hb] with z hz
  apply mul_right_cancel₀ hz
  rw [mul_assoc,mul_comm (f z),h,← Polynomial.eval_mul,he,Polynomial.eval_mul]

end SharpPeriods.HodgeCoordinates
