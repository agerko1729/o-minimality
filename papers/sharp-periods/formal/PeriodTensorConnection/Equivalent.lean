module

public import PeriodTensorConnection.Localization

@[expose] public section

/-!
# Canonical fiber identification on the principal open
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} {F : FormalConnection.Flat B (Fin r → B)} {q : A}
  (E : ApparentLattice.Extension F q) [IsLocalization.Away q B]

variable {L V : Type} [CommRing L] [Algebra ℂ L] [AddCommGroup V] [Module L V]
  (g : B →ₐ[ℂ] L) (f : A →ₐ[ℂ] L) (hf : ∀ a, g (algebraMap A B a) = f a)
  (S : Split A E.lattice) (e : System S f V)

def output : E.lattice →+ (Fin r → L) :=
  (copy g (standard L r)).comp E.lattice.subtype.toAddMonoidHom

include hf in
theorem equiv : ∃ l : V ≃ₗ[L] (Fin r → L), ∀ x, l (e.map x) = output E g x := by
  let t := output E g
  have ht (a : A) (x : E.lattice) : t (a • x) = f a • t x := by
    change copy g _ (a • x.val) = _
    rw [← IsScalarTower.algebraMap_smul B a, copy_smul,hf]
    rfl
  obtain ⟨v,hv⟩ := expand_map E g e.map (by simp only [hf,e.scale,implies_true])
  have h (x) : v (t x) = e.map x := hv x
  have h₁ : (e.lift t).comp v = LinearMap.id := determines E g _ _ fun x => by
    change e.lift t (v (t x)) = t x
    rw [h,e.mapped t ht]
  have h₂ : v.comp (e.lift t) = LinearMap.id := e.determines fun x => by
    rw [LinearMap.comp_apply,e.mapped t ht,h,LinearMap.id_apply]
  exact ⟨LinearEquiv.ofLinearMap (e.lift t) v h₁ h₂,e.mapped t ht⟩

end SharpPeriods.TensorConnection
