module

public import PeriodTensorConnection.System

@[expose] public section

/-!
# The tensor comparison associated to a system of dual generators
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

variable {A B M V : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [AddCommGroup M] [Module A M] [AddCommGroup V] [Module B V]
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)
  (S : Split A M) (f : A →ₐ[ℂ] B)

variable {S f} [Algebra A B] [IsScalarTower ℂ A B]
variable (e : System S (IsScalarTower.toAlgHom ℂ A B) V)

include e in
theorem System.change : ∃ l : B ⊗[A] M ≃ₗ[B] V, ∀ x, l (inc A B M x) = e.map x := by
  let _ : Module A V := Module.compHom V (algebraMap A B)
  have : IsScalarTower A B V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let j : M →ₗ[A] V := { e.map with map_smul' := e.scale }
  let g := j.liftBaseChange B
  let h := e.lift (inc A B M).toAddMonoidHom
  have hg (x : M) : g (inc A B M x) = e.map x := by
    change j.liftBaseChange B (1 ⊗ₜ[A] x) = _
    rw [LinearMap.liftBaseChange_tmul,one_smul]
    rfl
  have hh (x : M) : h (e.map x) = inc A B M x :=
    e.mapped _ (fun a y => inc_smul a y) x
  have he : g.comp h = LinearMap.id := e.determines fun x => by
    simp only [LinearMap.comp_apply,hh,hg,LinearMap.id_apply]
  have he' : h.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b x => simp only [coeff,map_smul,LinearMap.comp_apply,hg,hh,LinearMap.id_apply]
    | add _ _ u v => rw [map_add,map_add,u,v]
  exact ⟨LinearEquiv.ofLinearMap g h he he',hg⟩

end SharpPeriods.TensorConnection
