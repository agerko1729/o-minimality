module

public import PeriodFormalConnection.Intrinsic
public import PeriodCoframe.Coordinates

@[expose] public section

/-!
# Pullback on the coefficients of a free differential module
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
  (f : A →ₐ[ℂ] B) {V : Type} [AddCommGroup V] [Module B V] (e : Module.Basis (Fin r) B V)
  (δ : Derivation ℂ B B)

theorem chain (a : A) : δ (f a) = ∑ i, δ (f (D.x i)) * f (D.component i a) := by
  let U : Spread.Cross f.toRingHom := {
    op := δ.toLinearMap.toAddMonoidHom.comp f.toRingHom.toAddMonoidHom
    product := by
      intro u v
      change δ (f (u*v)) = δ (f u)*f v + f u*δ (f v)
      rw [map_mul,δ.leibniz]; simp only [smul_eq_mul]; ring }
  exact D.chain U (fun c => by
    change δ (f (algebraMap ℂ A c)) = 0
    rw [f.commutes,δ.map_algebraMap]) a

abbrev standard (A : Type) [CommRing A] (r : ℕ) := Pi.basisFun A (Fin r)

def copy : (Fin r → A) →+ V where
  toFun w := ∑ i, f (w i) • e i
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]

theorem copy_smul (a : A) (w : Fin r → A) : copy f e (a • w) = f a • copy f e w := by
  change (∑ i, f (a * w i) • e i) = f a • (∑ i, f (w i) • e i)
  simp only [map_mul,Finset.smul_sum,smul_smul]

@[simp] theorem copy_standard (i : Fin r) : copy f e (standard A r i) = e i := by
  change (∑ j, f (standard A r i j) • e j) = _
  simp [standard,Pi.basisFun_apply,Pi.single_apply,apply_ite]

theorem copy_repr (w : Fin r → A) (i : Fin r) : e.repr (copy f e w) i = f (w i) := by
  change e.repr (∑ j, f (w j) • e j) i = _
  simp [Finsupp.single_apply]

def contraction : (Fin r → A) →+ V where
  toFun w := ∑ i, δ (f (D.x i)) • copy f e (F.apply (D.component i) w)
  map_add' _ _ := by simp only [map_add,smul_add,Finset.sum_add_distrib]
  map_zero' := by simp

theorem contraction_smul (a : A) (w : Fin r → A) :
    contraction D F f e δ (a • w) = δ (f a) • copy f e w + f a • contraction D F f e δ w := by
  change (∑ i, δ (f (D.x i)) • copy f e (F.apply (D.component i) (a • w))) = _ + f a • (∑ i, δ (f (D.x i)) • copy f e (F.apply (D.component i) w))
  rw [chain D f δ a]
  simp only [F.leibniz,map_add,copy_smul,smul_add,Finset.sum_add_distrib,
    Finset.sum_smul,Finset.smul_sum,smul_smul,mul_comm (f a)]

end SharpPeriods.FreeConnection
