module

public import Mathlib.Data.Finsupp.Multiset
public import PeriodSpecializationModules.Model

@[expose] public section

/-!
# Multiplication by a symbol variable is consistent with differential order
-/

namespace SharpPeriods.SpecializationHolonomic

open Function SpecializationModules SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Words in commuting differential operators
-/

section Word

variable {n : ℕ} {N : Type} (d : Fin n → N → N)

def word (w : List (Fin n)) (x : N) : N := w.foldr d x

theorem word_cons (i : Fin n) (w : List (Fin n)) (x : N) :
    word d (i :: w) x = d i (word d w x) := rfl

theorem word_append (u v : List (Fin n)) (x : N) :
    word d (u ++ v) x = word d u (word d v x) := List.foldr_append

theorem word_power (i : Fin n) (k : ℕ) (x : N) :
    word d (List.replicate k i) x = (d i)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,word_cons,ih,iterate_succ_apply']

def Commutes := ∀ i j x, d i (d j x) = d j (d i x)

theorem permutes (h : Commutes d) {v w : List (Fin n)} (p : v.Perm w) (x : N) :
    word d v x = word d w x := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [word_cons,word_cons,ih]
  | swap i j w => exact h j i (word d w x)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def letters (a : Fin n →₀ ℕ) := (Finsupp.toMultiset a).toList

theorem letters_add (a b : Fin n →₀ ℕ) : (letters (a+b)).Perm (letters a ++ letters b) := by
  apply Multiset.coe_eq_coe.mp
  simp [letters,← Multiset.coe_add]

theorem letters_single (i : Fin n) (k : ℕ) :
    (letters (Finsupp.single i k)).Perm (List.replicate k i) := by
  apply Multiset.coe_eq_coe.mp
  simp only [letters,Multiset.coe_toList,Finsupp.toMultiset_single,Multiset.nsmul_singleton]
  induction k with
  | zero => rfl
  | succ k ih => rw [Multiset.replicate_succ,List.replicate_succ,ih]; rfl

end Word

/-!
## Homogeneous symbol action in affine coordinates
-/

section Symbol

open MvPolynomial

variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {n : ℕ} (d : Fin n → N → N)
  (j : ℕ) (x : N)

/-- Apply the degree-j terms to a representative of a graded
section. Coefficient functions multiply on the left. -/
def symbol : MvPolynomial (Fin n) A →ₗ[A] N :=
  (basisMonomials (Fin n) A).constr A fun a =>
    if (letters a).length = j then word d (letters a) x else 0

theorem symbol_one (a : Fin n →₀ ℕ) :
    symbol d j x (monomial a (1:A)) = if (letters a).length = j then word d (letters a) x else 0 := by
  have h : (basisMonomials (Fin n) A) a = monomial a (1:A) := congrFun (coe_basisMonomials _ _) a
  rw [← h,symbol,Module.Basis.constr_basis]

theorem symbol_monomial (a : Fin n →₀ ℕ) (c : A) :
    symbol d j x (monomial a c) = c • (if (letters a).length = j then word d (letters a) x else 0) := by
  have h : c • monomial a (1:A) = monomial a c := by rw [smul_monomial,smul_eq_mul,mul_one]
  rw [← h,map_smul,symbol_one]

theorem unary (h : Commutes d) (i : Fin n) (p : Polynomial A) :
    symbol d j x (Polynomial.aeval (X i : MvPolynomial _ A) p) = p.coeff j • (d i)^[j] x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.coeff_add,add_smul]
  | monomial k b =>
    have hs := letters_single i k
    rw [Polynomial.aeval_monomial,algebraMap_eq,C_mul_X_pow_eq_monomial,symbol_monomial,
      hs.length_eq,List.length_replicate,permutes d h hs,word_power,Polynomial.coeff_monomial]
    by_cases he : k = j <;> simp [he]

end Symbol

/-!
## Multiplication by a symbol variable is consistent with differential order
-/

section Raise

open MvPolynomial

variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {n : ℕ} (d : Fin n → N → N)
  (j : ℕ) (x : N)

theorem symbol_X (h : Commutes d) (p : MvPolynomial (Fin n) A) (i : Fin n) :
    symbol d j x (p * X i) = if j = 0 then 0 else symbol d (j-1) (d i x) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul,map_add,hp,hq,map_add]
    split <;> simp
  | monomial a c =>
    have hx : X i = monomial (Finsupp.single i 1) (1:A) := by rw [← X_pow_eq_monomial,pow_one]
    let u := letters a
    have hp : (letters (a + Finsupp.single i 1)).Perm (u ++ [i]) :=
      (letters_add _ _).trans ((letters_single i 1).append_left _)
    rw [hx,monomial_mul_monomial,mul_one,symbol_monomial,symbol_monomial,hp.length_eq,
      permutes d h hp,word_append,List.length_append,List.length_singleton]
    cases j with
    | zero => simp
    | succ j =>
      have hv : word d [i] x = d i x := rfl
      simp only [hv,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.add_left_inj,u]

end Raise

end
end SharpPeriods.SpecializationHolonomic
