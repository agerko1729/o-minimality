module

public import PeriodSpecializationDimension.Theorem
public import PeriodSpecializationHolonomic.Symbol

@[expose] public section

/-!
# Each direction has a principal symbol relation over the base
-/

namespace SharpPeriods.SpecializationHolonomic

open Function SpecializationModules SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## An exhaustive coherent order filtration for commuting operators
-/

section Order

open Submodule

variable (A : Type) [CommRing A] {N : Type} [AddCommGroup N] [Module A N] {n : ℕ} (d : Fin n → N → N)

/-- Differential generation from a single order. All coefficient
functions are on the left of the ordered derivatives. -/
def generated (P : Submodule A N) (k : ℕ) : Submodule A N :=
  span A {y | ∃ w : List (Fin n), w.length ≤ k ∧ ∃ x ∈ P, word d w x = y}

/-- Good order filtration in a commuting coordinate frame. -/
structure Good extends Specialization.Coherent A N where
  commutes : Commutes d
  raises : ∀ i p, Set.MapsTo (d i) (F p) (F (p+1))
  generation : ∃ p : ℤ, ∀ j : ℕ, F (p+j) ≤ generated A d (F p) j

variable {A d} (G : Good A d)

theorem Good.word_order (p : ℤ) (w : List (Fin n)) {x : N} (hx : x ∈ G.F p) :
    word d w x ∈ G.F (p + w.length) := by
  induction w with
  | nil => simpa [word] using hx
  | cons i w ih =>
    rw [word_cons,List.length_cons,Nat.cast_add,Nat.cast_one,← add_assoc]
    exact G.raises i _ ih

theorem Good.generated_le (p : ℤ) (j : ℕ) : generated A d (G.F p) j ≤ G.F (p+j) := by
  apply span_le.mpr
  rintro _ ⟨w,h,x,hx,rfl⟩
  exact G.increasing (add_le_add_right (Nat.cast_le.mpr h) p) (G.word_order p w hx)

end Order

/-!
## The annihilator ideal of the associated graded module
-/

section Ann

open MvPolynomial
variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {n : ℕ}
  {d : Fin n → N → N}
  (G : Good A d)

namespace Good

/-- An element of the symbol algebra annihilates the associated
graded module if each homogeneous component lowers the expected
order on every representative. -/
def annihilates (q : MvPolynomial (Fin n) A) : Prop :=
  ∀ (j : ℕ) (p : ℤ), ∀ x ∈ G.F p, symbol d j x q ∈ G.F (p+j-1)

theorem add {q r : MvPolynomial (Fin n) A} (hq : G.annihilates q) (hr : G.annihilates r) :
    G.annihilates (q+r) := by
  intro j p x hx
  rw [map_add]
  exact Submodule.add_mem _ (hq j p x hx) (hr j p x hx)

theorem variable_mul (i : Fin n) {q : MvPolynomial (Fin n) A} (hq : G.annihilates q) :
    G.annihilates (q * X i) := by
  intro j p x hx
  rw [symbol_X d j x G.commutes]
  cases j with
  | zero => simp
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,show p+↑(j+1)-1=p+1+↑j-1 by omega]
    exact hq j _ _ (G.raises i p hx)

theorem mul (r : MvPolynomial (Fin n) A) {q : MvPolynomial (Fin n) A} (hq : G.annihilates q) :
    G.annihilates (r*q) := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    intro j p x hx
    rw [← smul_eq_C_mul,map_smul]
    exact Submodule.smul_mem _ c (hq j p x hx)
  | add r s hr hs => rw [add_mul]; exact G.add hr hs
  | mul_X r i hr => rw [mul_right_comm]; exact G.variable_mul i hr

def ideal : Ideal (MvPolynomial (Fin n) A) where
  carrier := {q | G.annihilates q}
  zero_mem' := fun _ _ _ _ => by simp
  add_mem' := G.add
  smul_mem' _ _ := G.mul _

/-- Holonomicity in an affine coordinate chart, allowing the zero
module. The dimension is measured on the actual associated graded. -/
def Holonomic : Prop := ringKrullDim (MvPolynomial (Fin n) A ⧸ G.ideal) ≤ n

end Good

end Ann

/-!
## Each direction has a principal symbol relation over the base
-/

section Power

variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {n : ℕ}
  {d : Fin n → N → N}
  (G : Good A d) [Algebra ℂ A] [Algebra.Smooth ℂ A] [Nontrivial A]
  (F : Frame ℂ A (Fin n))

include F in
theorem Good.power (h : G.Holonomic) (i : Fin n) :
    ∃ (k : ℕ) (c : A), c ≠ 0 ∧ ∀ p x, x ∈ G.F p → c • (d i)^[k] x ∈ G.F (p+k-1) := by
  obtain ⟨q,hq,hi⟩ := SpecializationDimension.cotangent F G.ideal h i
  refine ⟨q.natDegree,q.leadingCoeff,Polynomial.leadingCoeff_ne_zero.mpr hq,?_⟩
  intro p x hx
  have he := hi q.natDegree p x hx
  rwa [unary d _ _ G.commutes,Polynomial.coeff_natDegree] at he

end Power

end
end SharpPeriods.SpecializationHolonomic
