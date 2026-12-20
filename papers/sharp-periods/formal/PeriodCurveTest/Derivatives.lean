module

public import PeriodDescent.Generic
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

/-!
# The chain rule through a separable field extension
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

section Separable

variable {K F L : Type} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [Algebra.IsSeparable K F]
  (f : F →ₐ[K] L)

/-- An additive derivative along an embedding is determined by
its values on the ground field. -/
theorem vanishes (h : F →+ L) (hp : ∀ x y, h (x*y) = h x * f y + f x * h y)
    (hb : ∀ c : K, h (algebraMap K F c) = 0) (x : F) : h x = 0 := by
  let : Algebra F L := f.toRingHom.toAlgebra
  let : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  let hu : F →ₗ[K] L :=
    { h with
      map_smul' c y := by
        change h (c • y) = c • h y
        rw [Algebra.smul_def,Algebra.smul_def,hp,hb,zero_mul,zero_add,f.commutes] }
  let D : Derivation K F L := Derivation.mk' hu (by
    intro y z
    change h (y*z) = f y * h z + f z * h y
    rw [hp,mul_comm (h y),add_comm])
  let := Algebra.FormallyUnramified.of_isSeparable K F
  change D x = 0
  rw [← D.liftKaehlerDifferential_comp_D,Subsingleton.elim (KaehlerDifferential.D K F x) 0,map_zero]

variable {n : ℕ} {D : Calculus K (Fin n)} {H : Calculus F (Fin n)} (h : Descent.Extends H D)
  (δ : RingDerivative L) (v : Fin n → L)

include h in
theorem chain (hb : ∀ y, δ.op (algebraMap K L y) = ∑ i, v i * algebraMap K L (D.diff i y)) (x : F) :
    δ.op (f x) = ∑ i, v i * f (H.diff i x) := by
  let u : F →+ L :=
    { toFun x := ∑ i, v i * f (H.diff i x)
      map_zero' := by simp
      map_add' _ _ := by simp only [map_add,mul_add,Finset.sum_add_distrib] }
  have hu (a b : F) : u (a*b) = u a * f b + f a * u b := by
    change (∑ i, v i * f (H.diff i (a*b))) = (∑ i, v i * f (H.diff i a)) * f b +
      f a * (∑ i, v i * f (H.diff i b))
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [H.product,map_add,map_mul,map_mul]; ring
  apply sub_eq_zero.mp
  refine vanishes f (δ.op.comp f.toRingHom.toAddMonoidHom - u) ?_ ?_ x
  · intro a b
    change δ.op (f (a*b)) - u (a*b) =
      (δ.op (f a)-u a)*f b + f a*(δ.op (f b)-u b)
    rw [map_mul,δ.product,hu]
    ring
  · intro y
    change δ.op (f (algebraMap K F y)) - (∑ i, v i * f (H.diff i (algebraMap K F y))) = 0
    rw [f.commutes,hb,sub_eq_zero]
    exact Finset.sum_congr rfl fun _ _ => by rw [h,f.commutes]

end Separable

section Scale

variable {L : Type} [Field L] (D : RingDerivative L)

def scale (c : L) : RingDerivative L where
  op :=
    { toFun x := c * D.op x
      map_zero' := by simp
      map_add' _ _ := by rw [map_add,mul_add] }
  product x y := by
    change c * D.op (x*y) = c * D.op x * y + x * (c * D.op y)
    rw [D.product]
    ring

def zeros : Subfield L where
  carrier := {x | D.op x = 0}
  zero_mem' := map_zero _
  one_mem' := D.one
  add_mem' hx hy := by rw [Set.mem_ofPred_eq,map_add,hx,hy,zero_add]
  neg_mem' hx := by rw [Set.mem_ofPred_eq,map_neg,hx,neg_zero]
  mul_mem' hx hy := by rw [Set.mem_ofPred_eq,D.product,hx,hy,zero_mul,mul_zero,add_zero]
  inv_mem' {x} hx := by
    by_cases e : x = 0
    · simp [e]
    have ht := D.product x x⁻¹
    rw [mul_inv_cancel₀ e,D.one,hx,zero_mul,zero_add] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left e

end Scale

end SharpPeriods.CurveTest
