module

public import PeriodFreeConnection.Scalar
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

/-!
# The product rule on tensors over a coframed algebra
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

variable {A B M : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [AddCommGroup M] [Module A M]
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)
  (δ : Derivation ℂ B B)

abbrev inc (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] : M →ₗ[A] B ⊗[A] M := mk A B M 1

omit [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] in
theorem inc_smul (a : A) (x : M) :
    inc A B M (a • x) = algebraMap A B a • inc A B M x := by
  rw [map_smul, IsScalarTower.algebraMap_smul]

def trans : M →+ B ⊗[A] M where
  toFun x := ∑ i, δ (algebraMap A B (D.x i)) • inc A B M (F.apply (D.component i) x)
  map_zero' := by simp
  map_add' _ _ := by simp only [map_add,smul_add,Finset.sum_add_distrib]

theorem trans_smul (a : A) (x : M) :
    trans D F δ (a • x) =
      δ (algebraMap A B a) • inc A B M x + algebraMap A B a • trans D F δ x := by
  have h := FreeConnection.chain D (IsScalarTower.toAlgHom ℂ A B) δ a
  change δ (algebraMap A B a) = ∑ i, δ (algebraMap A B (D.x i)) * algebraMap A B (D.component i a) at h
  rw [h]
  simp only [trans,AddMonoidHom.coe_mk,ZeroHom.coe_mk,F.leibniz,map_add,inc_smul,
    smul_add,Finset.sum_add_distrib,Finset.sum_smul,Finset.smul_sum,smul_smul,mul_comm (algebraMap A B a)]

def prod : B →+ M →+ B ⊗[A] M where
  toFun b := δ b • (inc A B M).toAddMonoidHom + b • trans D F δ
  map_zero' := by ext x; simp
  map_add' _ _ := by simp only [map_add,add_smul]; abel

theorem balanced (a : A) (b : B) (x : M) :
    prod D F δ (a • b) x = prod D F δ b (a • x) := by
  change δ (a • b) • inc A B M x + (a • b) • trans D F δ x =
    δ b • inc A B M (a • x) + b • trans D F δ (a • x)
  rw [Algebra.smul_def,δ.leibniz,inc_smul,trans_smul]
  simp only [smul_eq_mul,smul_add,smul_smul,add_smul,mul_comm (algebraMap A B a)]
  abel

def act := liftAddHom (prod D F δ) (balanced D F δ)

theorem pure (b : B) (x : M) :
    act D F δ (b ⊗ₜ[A] x) = δ b • inc A B M x + b • trans D F δ x :=
  liftAddHom_tmul _ _ _ _

end SharpPeriods.TensorConnection
