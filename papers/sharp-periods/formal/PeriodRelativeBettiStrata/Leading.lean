module

public import PeriodRelativeBettiStrata.Directions
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Highest coefficient of the restriction to an affine line
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set MvPolynomial
open scoped Classical

structure TopOf (p : Polynomial ℂ) (n : ℕ) (c : ℂ) : Prop where
  bound : p.natDegree ≤ n
  eq : p.coeff n = c

namespace TopOf

variable {p q : Polynomial ℂ} {m n : ℕ} {a b : ℂ}

theorem degree (h : TopOf p n a) (ha : a ≠ 0) : p ≠ 0 ∧ p.natDegree = n := by
  have hn : p.coeff n ≠ 0 := h.eq ▸ ha
  exact ⟨fun e => hn (by simp [e]),h.bound.antisymm (Polynomial.le_natDegree_of_ne_zero hn)⟩

theorem mul (h : TopOf p n a) (g : TopOf q m b) : TopOf (p*q) (n+m) (a*b) :=
  ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.bound g.bound),by
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h.bound g.bound,h.eq,g.eq]⟩

theorem prod {ι : Type} (s : Finset ι) (p : ι → Polynomial ℂ) (d : ι → ℕ) (f : ι → ℂ)
    (h : ∀ i ∈ s, TopOf (p i) (d i) (f i)) :
    TopOf (∏ i ∈ s, p i) (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem axis (x y : ℂ) (n : ℕ) : TopOf ((Polynomial.C x + Polynomial.C y * Polynomial.X)^n) n (y^n) := by
  let p := Polynomial.C x + Polynomial.C y * Polynomial.X
  have hd : p.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have he : p.coeff 1 = y := by simp [p]
  have hh := Polynomial.coeff_pow_of_natDegree_le (m := n) hd
  rw [mul_one,he] at hh
  exact ⟨Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hd).trans (mul_one _).le),hh⟩

end TopOf

variable {m : ℕ} (x u : Space m)

def line : Poly m →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (u i)*Polynomial.X)

theorem monomial (s : Fin m →₀ ℕ) (c : ℂ) :
    TopOf (line x u (MvPolynomial.monomial s c)) s.degree (MvPolynomial.eval u (MvPolynomial.monomial s c)) := by
  have h := TopOf.prod s.support _ _ _ (fun i _ => TopOf.axis (x i) (u i) (s i))
  have hc : TopOf (Polynomial.C c) 0 c := ⟨by simp,by simp⟩
  simpa only [line,coe_eval₂Hom,eval₂_monomial,eval_monomial,Finsupp.degree_apply,Finsupp.prod,zero_add]
    using hc.mul h

/-- The top coefficient is independent of the offset. -/
theorem leading (p : Poly m) : TopOf (line x u p) p.totalDegree (MvPolynomial.eval u (topPart p)) := by
  have h (s : Fin m →₀ ℕ) := monomial x u s (p.coeff s)
  have hh : line x u p = ∑ s ∈ p.support, line x u (MvPolynomial.monomial s (p.coeff s)) := by
    rw [← map_sum,← p.as_sum]
  rw [hh]
  constructor
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun s hs => (h s).bound.trans (le_totalDegree hs))
  · rw [Polynomial.finsetSum_coeff,topPart,homogeneousComponent_apply,map_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    by_cases he : s.degree = p.totalDegree
    · rw [ite_eq_left he,← he]
      exact (h s).eq
    · rw [ite_eq_right he]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h s).bound.trans_lt (lt_of_le_of_ne (le_totalDegree hs) he))

end SharpPeriods.RelativeBetti.Strata
