module

public import PeriodAlgebraicBundleShear.Delta

@[expose] public section

/-! # The polynomial potential for an arbitrary graph -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth SpecializationCenter MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem Delta.evaluation (B : Pattern n) :
    evaluate (B.comm (Delta.space K B)) = Algebra.lmul K (Poly K n) := by
  ext i : 1
  rw [evaluate_X]
  by_cases hi : B i = true <;> simp [Pattern.chosen,hi,Delta.space,Pattern.fourier,Weyl.action] <;> rfl

theorem outside {U V : Type} (e : U → V) (i : V) (hi : i ∉ range e) (p : MvPolynomial U K) :
    pderiv i (rename e p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (vars_rename e p h)
  exact hi ⟨j,hj⟩

structure Graph (K : Type) (n : ℕ) (U V : Type) [Field K] where
  label : U ⊕ V ≃ Fin n
  polynomial : U → MvPolynomial V K

namespace Graph

variable {U V : Type} (G : Graph K n U V)
def normal (i : U) : Fin n := G.label (.inl i)
def tangent (i : V) : Fin n := G.label (.inr i)
def pattern : Pattern n := fun i => (G.label.symm i).isLeft
def lift := MvPolynomial.rename (R := K) G.tangent

theorem normal_inj : Injective G.normal := G.label.injective.comp Sum.inl_injective
theorem tangent_inj : Injective G.tangent := G.label.injective.comp Sum.inr_injective
theorem distinct (i : U) (j : V) : G.normal i ≠ G.tangent j := G.label.injective.ne Sum.inl_ne_inr
@[simp] theorem left (i : U) : G.pattern (G.normal i) = true := by simp [pattern,normal]
@[simp] theorem right (i : V) : G.pattern (G.tangent i) = false := by simp [pattern,tangent]
@[simp] theorem normal_mass (i : U) : G.pattern.mass (G.normal i) = 1 := by simp [Pattern.mass,Pattern.chosen,weight]
@[simp] theorem tangent_mass (i : V) : G.pattern.mass (G.tangent i) = 0 := by simp [Pattern.mass,Pattern.chosen,weight]

theorem lifted (p : MvPolynomial V K) : IsWeightedHomogeneous G.pattern.mass (G.lift p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [lift,rename_C]; exact isWeightedHomogeneous_C _ _
  | add p q h g => rw [map_add]; exact h.add g
  | mul_X p i h =>
    have hx := isWeightedHomogeneous_X K G.pattern.mass (G.tangent i)
    rw [G.tangent_mass] at hx
    rw [map_mul,show G.lift (X i) = X (G.tangent i) from rename_X _ _]
    exact h.mul hx

@[simp] theorem normal_lift (i : U) (p : MvPolynomial V K) : pderiv (G.normal i) (G.lift p) = 0 :=
  outside _ _ (by rintro ⟨j,h⟩; exact G.distinct i j h.symm) p

@[simp] theorem tangent_lift (j : V) (p : MvPolynomial V K) : pderiv (G.tangent j) (G.lift p) = G.lift (pderiv j p) :=
  pderiv_rename G.tangent_inj j p

variable [Fintype U]
def potential : Poly K n := -∑ i, X (G.normal i) * G.lift (G.polynomial i)

theorem homogeneous : IsWeightedHomogeneous G.pattern.mass G.potential 1 := by
  apply IsWeightedHomogeneous.neg
  apply IsWeightedHomogeneous.sum
  intro i _
  have hx := isWeightedHomogeneous_X K G.pattern.mass (G.normal i)
  rw [G.normal_mass] at hx
  exact hx.mul (G.lifted _)

theorem normal_deriv (i : U) : pderiv (G.normal i) G.potential = -G.lift (G.polynomial i) := by
  simp [potential,pderiv_X,Pi.single_apply,G.normal_inj.eq_iff]

theorem tangent_deriv (j : V) : pderiv (G.tangent j) G.potential =
    -∑ i, X (G.normal i) * G.lift (pderiv j (G.polynomial i)) := by
  simp [potential,G.distinct]

end Graph

end SharpPeriods.AlgebraicBundleShear


end

/-! ## Differential operators for a polynomial graph -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth SpecializationCenter MvPolynomial
namespace Graph
variable {K U V : Type} [Field K] [Fintype U] {n : ℕ} (G : Graph K n U V)

def change {M : Type} [AddCommGroup M] [Module K M] (P : Weyl K n M) :=
  G.pattern.shear P G.potential G.homogeneous

def module' := (G.change (Delta.space K G.pattern)).weyl

theorem criterion : Criterion G.module' := (G.change _).criterion (Delta.criterion K _)
theorem holonomic : G.module'.Holonomic := (G.change _).holonomic (Delta.holonomic K _)

theorem act (i : Symbol n) (v : Poly K n) :
    G.module'.action i v = (Delta.space K G.pattern).action i v + G.pattern.correction G.potential i * v := by
  rw [module',Shear.action,Shear.op,LinearMap.add_apply]
  change _ + evaluate (G.pattern.comm _) _ v = _
  rw [Delta.evaluation]
  rfl

theorem normal_x (i : U) (v : Poly K n) :
    G.module'.x (G.normal i) v = G.lift (G.polynomial i) * v - pderiv (G.normal i) v := by
  change G.module'.action (.inl (G.normal i)) v = _
  rw [act]
  simp [Delta.space,Pattern.fourier,Delta.standard,Weyl.action,Pattern.correction,G.normal_deriv,sub_eq_add_neg,add_comm]

theorem normal_d (i : U) (v : Poly K n) : G.module'.d (G.normal i) v = X (G.normal i) * v := by
  change G.module'.action (.inr (G.normal i)) v = _
  rw [act]
  simp [Delta.space,Pattern.fourier,Delta.standard,Weyl.action,Pattern.correction,Polynomials.mult]

theorem tangent_x (i : V) (v : Poly K n) : G.module'.x (G.tangent i) v = X (G.tangent i) * v := by
  change G.module'.action (.inl (G.tangent i)) v = _
  rw [act]
  simp [Delta.space,Pattern.fourier,Delta.standard,Weyl.action,Pattern.correction,Polynomials.mult]

theorem tangent_d (j : V) (v : Poly K n) :
    G.module'.d (G.tangent j) v = pderiv (G.tangent j) v -
      (∑ i, X (G.normal i) * G.lift (pderiv j (G.polynomial i))) * v := by
  change G.module'.action (.inr (G.tangent j)) v = _
  rw [act]
  simp [Delta.space,Pattern.fourier,Delta.standard,Weyl.action,Pattern.correction,G.tangent_deriv,sub_eq_add_neg]

end Graph

end SharpPeriods.AlgebraicBundleShear
