module

public import PeriodRelativeBettiComplex.Faces
public import PeriodCycles.Refine

@[expose] public section

/-!
# The graded complex of actual complex singular chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open CategoryTheory Cycles.Chains
open scoped Classical

variable (X : TopCat.{0})

abbrev Chains := ∀ n, Chain X n

def degree (k : ℤ) : Submodule ℂ (Chains X) where
  carrier := {z | ∀ n : ℕ, k ≠ n → z n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' h g i e := by simp [h i e,g i e]
  smul_mem' a _ h i e := by simp [h i e]

def differential : Chains X →ₗ[ℂ] Chains X :=
  LinearMap.pi fun n => (boundary X n).comp (LinearMap.proj (n+1))

abbrev singular : Complex where
  V := Chains X
  grade := degree X
  negative k e := bot_unique fun _ h => funext fun i => h i (by omega)
  d := differential X
  lowers {k x} h n e := by
    change boundary X n (x (n+1)) = 0
    rw [h (n+1) (by omega),map_zero]
  square u := funext fun i => boundary_squared (u (i+1+1))

variable {X} {Y Z : TopCat.{0}}

def send (f : C(X,Y)) : Map (singular X) (singular Y) where
  toLinear := LinearMap.pi fun n => (mapping f n).comp (LinearMap.proj n)
  graded {k x} h n e := by
    change mapping f n (x n) = 0
    rw [h n e,map_zero]
  commutes z := funext fun n => boundary_mapping f (z (n+1))

theorem send_apply (f : C(X,Y)) (z : Chains X) (n : ℕ) : send f z n = mapping f n (z n) := rfl

theorem send_comp (g : C(Y,Z)) (f : C(X,Y)) : send (g.comp f) = (send g).comp (send f) :=
  Map.ext fun x => funext fun n => mapping_comp g f (x n)

theorem send_id (X : TopCat.{0}) : send (ContinuousMap.id X) = Map.id (singular X) := by
  apply Map.ext
  intro x
  funext n
  exact mapping_id (x n)

theorem send_eq {W : TopCat.{0}} (f : C(X,Y)) (g : C(Y,Z)) (u : C(X,W)) (v : C(W,Z))
    (e : ∀ x, g (f x) = v (u x)) (z : Chains X) : send g (send f z) = send v (send u z) := by
  have he : g.comp f = v.comp u := ContinuousMap.ext e
  rw [← Map.comp_apply,← Map.comp_apply,← send_comp,← send_comp,he]

theorem send_inverse (f : C(X,Y)) (g : C(Y,X)) (h : Function.LeftInverse g f) (z : Chains X) :
    send g (send f z) = z := by
  rw [← Map.comp_apply,← send_comp,show g.comp f = ContinuousMap.id X from ContinuousMap.ext h,send_id]
  rfl

theorem send_homeo (e : X ≃ₜ Y) : (send (⟨e,e.continuous⟩ : C(X,Y))).Quasi :=
  Map.inverse (r := send ⟨e.symm,e.symm.continuous⟩)
    (send_inverse _ _ e.symm_apply_apply) (send_inverse _ _ e.apply_symm_apply)

end SharpPeriods.Hyperdescent
