module

public import PeriodTensorConnection.Scalar

@[expose] public section

/-!
# The derivative on a module after extension of scalars
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

variable {A B M : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [AddCommGroup M] [Module A M]
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)
  (δ : Derivation ℂ B B)

omit [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] in
theorem coeff (b : B) (x : M) : b ⊗ₜ[A] x = b • inc A B M x := by
  change _ = b • (1 ⊗ₜ[A] x)
  rw [smul_tmul',smul_eq_mul,mul_one]

theorem rule (b : B) (w : B ⊗[A] M) :
    act D F δ (b • w) = δ b • w + b • act D F δ w := by
  induction w using TensorProduct.inductionOn with
  | tmul c x =>
    rw [smul_tmul',smul_eq_mul,pure,pure,coeff,δ.leibniz]
    simp only [smul_eq_mul,add_smul,smul_add,smul_smul,mul_comm c (δ b)]
    abel
  | add _ _ h h' =>
    simp only [smul_add,map_add,h,h']
    abel

theorem gen (x : M) : act D F δ (inc A B M x) = trans D F δ x := by
  change act D F δ (1 ⊗ₜ[A] x) = _
  simp [pure]

theorem unique (g : B ⊗[A] M →+ B ⊗[A] M)
    (hr : ∀ b w, g (b • w) = δ b • w + b • g w)
    (he : ∀ x, g (inc A B M x) = trans D F δ x) : g = act D F δ := by
  apply AddMonoidHom.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul c x => rw [pure,coeff,hr,he]
  | add _ _ h h' => rw [map_add,map_add,h,h']

def operators : Derivation ℂ B B →ₗ[B] (B ⊗[A] M →+ B ⊗[A] M) where
  toFun := act D F
  map_add' t s := by
    symm
    refine unique D F _ _ (fun b w => ?_) (fun i => ?_)
    · simp only [AddMonoidHom.add_apply,rule,Derivation.add_apply,add_smul,smul_add]
      abel
    · simp only [AddMonoidHom.add_apply,gen,trans,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
        Derivation.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' b t := by
    symm
    refine unique D F _ _ (fun c w => ?_) (fun i => ?_)
    · simp only [AddMonoidHom.smul_apply,rule,Derivation.smul_apply,smul_eq_mul,smul_add,
        smul_smul,RingHom.id_apply,mul_comm b c]
    · simp only [AddMonoidHom.smul_apply,gen,trans,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
        Derivation.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]


end SharpPeriods.TensorConnection
