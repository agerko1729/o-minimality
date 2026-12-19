module

public import PeriodDeRham.Completion
public import PeriodDeRham.Exterior

@[expose] public section

/-!
# Completed exterior powers

The algebraic identification on finite words
extends to an isomorphism of adic completions.
No finite generation hypotheses are needed.
-/

noncomputable section

set_option autoImplicit false

open scoped Classical

namespace SharpPeriods.DeRham

namespace Adic

variable {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (I : Ideal A) (f : M →ₗ[A] N)

theorem bounded : Respects I I 0 f.toAddMonoidHom := linear I f

def change : AdicCompletion I M →ₗ[A] AdicCompletion I N where
  toFun := (bounded I f).extend
  map_add' := (bounded I f).extend.map_add
  map_smul' a x := by
    refine Adic.ext (fun r => ?_)
    have hx := lifts I r x
    refine ⟨_,(bounded I f).lifting (hx.smul a),?_⟩
    change Lifts I r (a • _) (f (a • _))
    rw [map_smul]
    exact ((bounded I f).lifting hx).smul a

theorem change_lift {r : ℕ} {x : AdicCompletion I M} {v : M} (h : Lifts I r x v) :
    Lifts I r (change I f x) (f v) := (bounded I f).lifting h

theorem inverse (g : N →ₗ[A] M) (h : Function.LeftInverse g f) :
    (change I g).comp (change I f) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Adic.ext (fun r => ?_)
  have hv := lifts I r x
  exact ⟨_,change_lift I g (change_lift I f hv),by rw [h]; exact hv⟩

def iso (e : M ≃ₗ[A] N) : AdicCompletion I M ≃ₗ[A] AdicCompletion I N :=
  LinearEquiv.ofLinearMap (change I e.toLinearMap) (change I e.symm.toLinearMap)
    (inverse I _ _ e.apply_symm_apply) (inverse I _ _ e.symm_apply_apply)

end Adic

variable (K : Type) {A : Type} [CommRing K] [CommRing A] [Algebra K A] (I : Ideal A) (n : ℕ)

def completedExterior : Completed K I n ≃ₗ[A] AdicCompletion I (Exterior K A n) :=
  Adic.iso I (exterior K A n)

theorem completedExterior_lift {r : ℕ} {x : Completed K I n} {v : Omega K A n} (h : Adic.Lifts I r x v) :
    Adic.Lifts I r (completedExterior K I n x) (exterior K A n v) :=
  Adic.change_lift I (exterior K A n).toLinearMap h

def Claims : Prop :=
  (∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (I : Ideal A) (n : ℕ),
    (∀ w : Word A n, exterior K A n (symbol K w) = onWords K A n w) ∧
    (∀ r (x : Completed K I n) (v : Omega K A n), Adic.Lifts I r x v →
      Adic.Lifts I r (completedExterior K I n x) (exterior K A n v)) ∧
    (∀ r (x : Completed K I n) v, Adic.Lifts I (r+1) x v →
      Adic.Lifts I r (differentiate K I n x) (d K A n v)) ∧
    (∀ x : Completed K I n, differentiate K I (n+1) (differentiate K I n x) = 0)) ∧
  ∀ (K A B : Type) [CommRing K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (I : Ideal A) (J : Ideal B) (f : A →ₐ[K] B) (h : I ≤ J.comap f) (n : ℕ) (x : Completed K I n),
    transfer f h (n+1) (differentiate K I n x) = differentiate K J n (transfer f h n x)

theorem verified : Claims :=
  ⟨fun K A _ _ _ I n => ⟨exterior_symbol K A n,fun _ _ _ h => completedExterior_lift K I n h,
    fun _ _ _ h => d_lift h,differentiate_squared⟩,fun _ _ _ _ _ _ _ _ _ _ f h _ x => commute f h x⟩

end SharpPeriods.DeRham