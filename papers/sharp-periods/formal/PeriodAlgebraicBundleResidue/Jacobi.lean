module

public import PeriodCoframe.Coordinates
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-! # Jacobi’s determinant formula in a commutative differential ring -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open Cartan
namespace Jacobi
variable {I R : Type} [CommRing R] (D : SharpPeriods.Lattice.RingDerivative R)

theorem product (a : I → R) (s : Finset I) :
    D.op (∏ i ∈ s, a i) = ∑ j ∈ s, ∏ i ∈ s, if i=j then D.op (a i) else a i := by
  induction s using Finset.induction with
  | empty => simp [D.one]
  | insert k s hs ih =>
    rw [Finset.prod_insert hs,D.product,ih,Finset.sum_insert hs,Finset.mul_sum]
    congr 1
    · rw [Finset.prod_insert hs,ite_eq_left rfl]
      congr 1
      exact Finset.prod_congr rfl fun i hi => (ite_eq_right (show i ≠ k from fun e => hs (e ▸ hi))).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hs,ite_eq_right (show k ≠ j from fun e => hs (e ▸ hj))]

variable [Fintype I] (A : Matrix I I R)
theorem columns : D.op A.det = ∑ j, (A.updateCol j (fun i => D.op (A i j))).det := by
  simp only [Matrix.det_apply,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change D.op ((Equiv.Perm.sign σ : ℤ) • _) = ∑ j, (Equiv.Perm.sign σ : ℤ) • _
  rw [map_zsmul,product,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.updateCol_apply]
  by_cases h : i = j <;> simp [h]

theorem determinant (B : Matrix I I R) (h : A*B=1) :
    D.op A.det = (∑ j, ∑ i, B j i * D.op (A i j)) * A.det := by
  rw [columns,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  let v := fun i => D.op (A i j)
  let c := B.mulVec v
  have e : v = fun k => ∑ i, c i • A k i := by
    have he : A.mulVec c = v := by rw [show c = B.mulVec v from rfl,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
    rw [← he]
    funext k
    simp [Matrix.mulVec,dotProduct,mul_comm]
  change (A.updateCol j v).det = c j • A.det
  rw [e,Matrix.det_updateCol_sum]

end Jacobi

end SharpPeriods.AlgebraicBundleResidue


end

/-! ## Change of volume element between differential coframes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open Cartan Spread
namespace Jacobi

variable {K R I : Type} [Field K] [CommRing R] [Algebra K R] [Fintype I]
    (X Y : Coframe.Coordinates K R I)

def jac : Matrix I I R := fun i j => (X.frame j).op (Y.x i)

theorem chain (j : I) (v : R) : (X.frame j).op v = ∑ i, jac X Y i j * (Y.frame i).op v :=
  Y.chain (Cross.fromTarget (RingHom.id R) (X.frame j)) (X.base j) v

theorem inverse : jac X Y * jac Y X = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  calc
    _ = ∑ k, jac Y X k j * (X.frame k).op (Y.x i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [← chain,Y.dual]; simp only [eq_comm]

def rho := (jac Y X).det

theorem unit : (jac X Y).det * rho X Y = 1 := by rw [rho,← Matrix.det_mul,inverse,Matrix.det_one]

theorem divergence (k : I) :
    (X.frame k).op (jac X Y).det = (∑ i, (Y.frame i).op (jac X Y i k)) * (jac X Y).det := by
  rw [determinant (X.frame k) _ _ (inverse X Y),Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chain Y X i]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (X.commute k j (Y.x i))

theorem density (k : I) :
    (X.frame k).op (rho X Y) + (∑ i, (Y.frame i).op (jac X Y i k)) * rho X Y = 0 := by
  have hu := unit X Y
  have he := congrArg (X.frame k).op hu
  rw [(X.frame k).product,(X.frame k).one,divergence] at he
  apply (isUnit_iff_exists_inv.mpr ⟨_,hu⟩).mul_left_cancel
  rw [mul_zero,← he]
  ring

/-- Integration by parts in coordinates after the Jacobian change. -/
theorem parts (k : I) (a : R) :
    ∑ i, (Y.frame i).op (jac X Y i k * (a * rho X Y)) = (X.frame k).op a * rho X Y := by
  calc
    _ = (∑ i, (Y.frame i).op (jac X Y i k)) * (a*rho X Y) + (X.frame k).op (a*rho X Y) := by
      rw [Finset.sum_mul,chain X Y k,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Y.frame i).product _ _
    _ = (X.frame k).op a * rho X Y + a*((X.frame k).op (rho X Y) +
        (∑ i, (Y.frame i).op (jac X Y i k)) * rho X Y) := by rw [(X.frame k).product]; ring
    _ = _ := by rw [density,mul_zero,add_zero]

end Jacobi

end SharpPeriods.AlgebraicBundleResidue
