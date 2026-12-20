module

public import PeriodFreeConnection.Scalar

@[expose] public section

/-!
# Extending a pulled-back derivative by the Leibniz rule
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
  (f : A →ₐ[ℂ] B) {V : Type} [AddCommGroup V] [Module B V] (e : Module.Basis (Fin r) B V)
  (δ : Derivation ℂ B B)

def act : V →+ V where
  toFun w := ∑ i, (δ (e.repr w i) • e i +
    e.repr w i • contraction D F f e δ (standard A r i))
  map_add' _ _ := by
    simp only [map_add,Finsupp.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_zero' := by simp

theorem rule (b : B) (w : V) :
    act D F f e δ (b • w) = δ b • w + b • act D F f e δ w := by
  change (∑ i, (δ (e.repr (b • w) i) • e i +
    e.repr (b • w) i • contraction D F f e δ (standard A r i))) =
    δ b • w + b • (∑ i, (δ (e.repr w i) • e i +
    e.repr w i • contraction D F f e δ (standard A r i)))
  conv_rhs => lhs; rw [← e.sum_repr w]
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,δ.leibniz,add_smul,smul_add,smul_smul,
    Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (e.repr w _) (δ b)]
  abel

theorem gen (i : Fin r) :
    act D F f e δ (e i) = contraction D F f e δ (standard A r i) := by
  change (∑ j, (δ (e.repr (e i) j) • e j + e.repr (e i) j • _)) = _
  simp [Finsupp.single_apply,apply_ite]

theorem unique (g : V →+ V) (hr : ∀ b w, g (b • w) = δ b • w + b • g w)
    (he : ∀ i, g (e i) = contraction D F f e δ (standard A r i)) : g = act D F f e δ := by
  ext w
  conv_lhs => rw [← e.sum_repr w,map_sum]
  simp only [hr,he]
  rfl

theorem copied (w : Fin r → A) :
    act D F f e δ (copy f e w) = contraction D F f e δ w := by
  rw [← (standard A r).sum_repr w]
  simp only [map_sum,copy_smul,contraction_smul,copy_standard,rule,gen]

def operators : Derivation ℂ B B →ₗ[B] (V →+ V) where
  toFun := act D F f e
  map_add' t s := by
    symm
    refine unique D F f e _ _ (fun b w => ?_) (fun i => ?_)
    · simp only [AddMonoidHom.add_apply,rule,Derivation.add_apply,add_smul,smul_add]
      abel
    · simp only [AddMonoidHom.add_apply,gen,contraction,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
        Derivation.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' b t := by
    symm
    refine unique D F f e _ _ (fun c w => ?_) (fun i => ?_)
    · simp only [AddMonoidHom.smul_apply,rule,Derivation.smul_apply,smul_eq_mul,smul_add,
        smul_smul,RingHom.id_apply,mul_comm b c]
    · simp only [AddMonoidHom.smul_apply,gen,contraction,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
        Derivation.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

end SharpPeriods.FreeConnection
