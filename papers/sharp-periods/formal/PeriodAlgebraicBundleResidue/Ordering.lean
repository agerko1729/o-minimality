module

public import PeriodAlgebraicBundleResidue.Jacobi
public import PeriodAlgebraicBundleShear.Graph
public import PeriodAlgebraicBundleForms.Affine

@[expose] public section

/-! # Ordered differentiation of polynomial densities -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open AlgebraicBundleShear
open scoped IsMulCommutative

variable {K S I : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    (G : Graph K n I I)

/-- Old coordinates and the new polynomial coordinates on the étale locus. -/
structure Patch (G : Graph K n I I) (S : Type) [CommRing S] [Algebra K S] where
  old : Coframe.Coordinates K S I
  new : Coframe.Coordinates K S I
  rule : ∀ i, new.x i = MvPolynomial.aeval old.x (G.polynomial i)

namespace Patch
variable {G} (A : Patch G S)

abbrev End := Module.End K S
def multiply (i : I) : End (K := K) (S := S) := Algebra.lmul K S (A.old.x i)
def D (i : I) : End (K := K) (S := S) := (A.new.component i).toLinearMap

/-- Differentiations on the left and multiplications on the right commute. -/
def variable' (j : Fin n) : Module.End K (Module.End K S) :=
  Sum.elim (fun i => LinearMap.mulLeft K (A.D i)) (fun i => LinearMap.mulRight K (A.multiply i)) (G.label.symm j)

@[simp] theorem normal (i : I) : A.variable' (G.normal i) = LinearMap.mulLeft K (A.D i) := by
  simp [variable',Graph.normal]
@[simp] theorem tangent (i : I) : A.variable' (G.tangent i) = LinearMap.mulRight K (A.multiply i) := by
  simp [variable',Graph.tangent]

theorem commutes (i j : Fin n) : Commute (A.variable' i) (A.variable' j) := by
  obtain ⟨a,rfl⟩ := G.label.surjective i
  obtain ⟨b,rfl⟩ := G.label.surjective j
  simp only [variable',Equiv.symm_apply_apply]
  rcases a with a|a <;> rcases b with b|b <;>
    refine LinearMap.ext fun T => LinearMap.ext fun v => ?_
  · exact A.new.commute a b (T v)
  · rfl
  · rfl
  · exact congrArg T (mul_left_comm _ _ v)

def operators := Algebra.adjoin K (range A.variable')
instance : IsMulCommutative A.operators :=
  Algebra.isMulCommutative_adjoin K (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _; exact A.commutes i j)

def axes (i : Fin n) : A.operators := ⟨_,Algebra.subset_adjoin (mem_range_self i)⟩
def polynomial : Poly K n →ₐ[K] Module.End K (Module.End K S) := A.operators.val.comp (MvPolynomial.aeval A.axes)

@[simp] theorem polynomial_X (i : Fin n) : A.polynomial (MvPolynomial.X i) = A.variable' i := by
  simp [polynomial,axes]

variable [Fintype I]
def rho := Jacobi.rho A.old A.new
def ordered : Poly K n →ₗ[K] S :=
  (LinearMap.applyₗ A.rho).comp ((LinearMap.applyₗ (1 : Module.End K S)).comp A.polynomial.toLinearMap)
def scalar := MvPolynomial.aeval (R := K) A.old.x

theorem ordered_d (i : I) (p : Poly K n) :
    A.ordered (G.module'.d (G.normal i) p) = A.D i (A.ordered p) := by
  rw [G.normal_d]
  change A.polynomial (_ * _) 1 A.rho = _
  rw [map_mul,polynomial_X,normal]
  rfl

omit [Fintype I] in
theorem lifted (p : MvPolynomial I K) :
    A.polynomial (G.lift p) 1 = Algebra.lmul K S (A.scalar p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [← MvPolynomial.algebraMap_eq,AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply]
  | add p q h g => rw [map_add,map_add,LinearMap.add_apply,h,g,map_add,map_add]
  | mul_X p j h =>
    rw [mul_comm,map_mul,map_mul,show G.lift (MvPolynomial.X j) = _ from MvPolynomial.rename_X _ _,
      polynomial_X,tangent,Module.End.mul_apply,h]
    change Algebra.lmul K S (A.scalar p) * Algebra.lmul K S (A.old.x j) = _
    rw [← map_mul,map_mul A.scalar,scalar,MvPolynomial.aeval_X,mul_comm]

theorem ordered_lift (p : MvPolynomial I K) : A.ordered (G.lift p) = A.scalar p * A.rho := by
  change A.polynomial (G.lift p) 1 A.rho = _
  rw [lifted]; rfl

end Patch

end SharpPeriods.AlgebraicBundleResidue


end

/-! ## Projection and restriction identities for the ordered residue -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open AlgebraicBundleShear MvPolynomial
variable {K S I J : Type} [Field K] [CommRing S] [Algebra K S] [Fintype I] {n : ℕ}

theorem generated (G : Graph K n I J) (H : Poly K n → Prop) (hl : ∀ a, H (G.lift a))
    (ha : ∀ p q, H p → H q → H (p+q)) (hd : ∀ i p, H p → H (G.module'.d (G.normal i) p))
    (p : Poly K n) : H p := by
  have hh : ∀ a, H (p * G.lift a) := by
    induction p using MvPolynomial.induction_on with
    | C c => intro a; rw [← show G.lift (C c) = C c from rename_C _ _,← map_mul]; exact hl _
    | add p q h g => intro a; rw [add_mul]; exact ha _ _ (h a) (g a)
    | mul_X p j h =>
      intro a
      obtain ⟨i|i,rfl⟩ := G.label.surjective j
      · change H (p * X (G.normal i) * G.lift a)
        rw [mul_comm p,mul_assoc,← G.normal_d]
        exact hd _ _ (h a)
      · change H (p * X (G.tangent i) * G.lift a)
        rw [mul_assoc,← show G.lift (X i) = X (G.tangent i) from rename_X _ _,← map_mul]
        exact h _
  simpa using hh 1

omit [Fintype I] in
theorem coordinate_polynomial (B : Coframe.Coordinates K S I) (i : I) (p : MvPolynomial I K) :
    (B.frame i).op (aeval B.x p) = aeval B.x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [B.base]
  | add p q h g => simp only [map_add,h,g]
  | mul_X p j h =>
    rw [map_mul,(B.frame i).product,h,pderiv_mul,map_add,map_mul,map_mul,aeval_X,B.dual]
    by_cases he : i=j <;> simp [he]

namespace Patch
variable {G : Graph K n I I} (A : Patch G S)

omit [Fintype I] in
theorem jac (i j : I) : A.scalar (pderiv j (G.polynomial i)) = Jacobi.jac A.old A.new i j := by
  rw [Jacobi.jac,A.rule,coordinate_polynomial]; rfl

theorem ordered_x (i : I) (p : Poly K n) :
    A.ordered (G.module'.x (G.normal i) p) = A.new.x i * A.ordered p := by
  induction p using generated G with
  | hl a =>
    rw [G.normal_x,G.normal_lift,sub_zero,← map_mul,ordered_lift,ordered_lift,map_mul,A.rule,mul_assoc]
    rfl
  | ha p q h g => simp only [map_add,h,g,mul_add]
  | hd j p h =>
    have he := G.module'.dx_apply (G.normal j) (G.normal i) p
    simp only [G.normal_inj.eq_iff] at he
    have hh := congrArg A.ordered he
    rw [map_sub,ordered_d,h] at hh
    change (A.new.frame j).op (A.new.x i * _) - _ = _ at hh
    rw [(A.new.frame j).product,A.new.dual] at hh
    rw [ordered_d]
    change _ = A.new.x i * (A.new.frame j).op (A.ordered p)
    by_cases hji : j=i <;> simp only [hji,↓reduceIte,one_mul,zero_mul,map_zero,zero_add] at hh ⊢ <;> grind

theorem ordered_tangent (j : I) (p : Poly K n) :
    A.ordered (G.module'.d (G.tangent j) p) = 0 := by
  induction p using generated G with
  | hl a =>
    rw [G.tangent_d,G.tangent_lift,Finset.sum_mul,map_sub,map_sum,ordered_lift]
    apply sub_eq_zero.mpr
    have eq := Jacobi.parts A.old A.new j (A.scalar a)
    calc
      _ = (A.old.frame j).op (A.scalar a) * A.rho := by rw [scalar,coordinate_polynomial]
      _ = ∑ i, (A.new.frame i).op (Jacobi.jac A.old A.new i j * (A.scalar a * A.rho)) := eq.symm
      _ = _ := Finset.sum_congr rfl fun i _ => by
        rw [mul_assoc,← map_mul,← G.normal_d,ordered_d,ordered_lift,map_mul A.scalar,jac,mul_assoc]
        rfl
  | ha p q h g => simp only [map_add,h,g,add_zero]
  | hd i p h =>
    have ht := DFunLike.congr_fun (G.module'.dd (G.tangent j) (G.normal i)).eq p
    simp only [Module.End.mul_apply] at ht
    rw [ht,ordered_d,h,map_zero]

end Patch

end SharpPeriods.AlgebraicBundleResidue
