module

public import PeriodCech.Fraction
public import PeriodCech.Polynomial

@[expose] public section

/-!
# A complex fraction in real coordinates has at most twice the degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes MvPolynomial ComplexPolynomial
open Sphere (read write CSpace)

/-- Complex coordinates regular on a principal open set. -/
structure ComplexFraction (n p : ℕ) where
  num : Fin p → CPoly n
  den : CPoly n

namespace ComplexFraction

variable {n p d : ℕ} (R : ComplexFraction n p)

def value (x : CSpace n) : CSpace p := fun i => eval x (R.num i) / eval x R.den

def real : Fraction (n+n) (p+p) where
  den := sq R.den
  num := Fin.append (fun i => re (R.num i) * re R.den + im (R.num i) * im R.den)
    (fun i => im (R.num i) * re R.den - re (R.num i) * im R.den)

theorem window (x : Sphere.Space n) : x ∈ R.real.window ↔ eval (read x) R.den ≠ 0 :=
  not_congr (sq_zero R.den x)

theorem evaluates (x : Sphere.Space n) : R.real.value x = write (R.value (read x)) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp only [Fraction.value,real,write,value,Fin.append_left,map_add,map_mul,sq_eval,re,im,
      ComplexPolynomial.evaluates,Complex.div_re,add_div]
    rfl
  | right i =>
    simp only [Fraction.value,real,write,value,Fin.append_right,map_sub,map_mul,sq_eval,re,im,
      ComplexPolynomial.evaluates,Complex.div_im,sub_div]
    rfl

theorem bounded (h : ∀ i, (R.num i).totalDegree ≤ d) (hd : R.den.totalDegree ≤ d) :
    R.real.Bounded (d+d) := by
  have hm (l l' : ℂ →L[ℝ] ℝ) (i) :
      (component (R.num i) l * component R.den l').totalDegree ≤ d+d :=
    (totalDegree_mul ..).trans (Nat.add_le_add ((degree _ l).trans (h i)) ((degree _ l').trans hd))
  refine ⟨fun i => ?_,sq_degree _ hd⟩
  induction i using Fin.addCases with
  | left i =>
    simp only [real,Fin.append_left]
    exact (totalDegree_add ..).trans (max_le (hm _ _ _) (hm _ _ _))
  | right i =>
    simp only [real,Fin.append_right]
    exact (totalDegree_sub ..).trans (max_le (hm _ _ _) (hm _ _ _))

end ComplexFraction
end SharpPeriods.Cech
