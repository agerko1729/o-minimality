module

public import PeriodKoszul.Quotient

@[expose] public section

/-!
# Completed principal sections as compatible systems of localized thickenings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Submodule

namespace Away
variable {R : Type*} [CommRing R] (I : Ideal R) (r : R)
  {M : Type*} [AddCommGroup M] [Module R M]

variable (M) in
abbrev step (n : ℕ) := AdicCompletion.transitionMap I M n.le_succ

variable (M) in
theorem step_surj (n : ℕ) : Function.Surjective (step I M n) := by
  intro w
  obtain ⟨v,rfl⟩ := (multiples (I^n) M).mkQ_surjective w
  exact ⟨reduce (I^(n+1)) M v,rfl⟩

variable (M) in
def layer (n : ℕ) : AdicCompletion I (Loc r M) →ₗ[R] Loc r (Modulo (I^n) M) :=
  (quotientEquiv (I^n) M r).toLinearMap.comp (AdicCompletion.eval I _ n)

theorem layer_ext {v w : AdicCompletion I (Loc r M)} (h : ∀ n, layer I r M n v = layer I r M n w) :
    v = w := AdicCompletion.ext fun n => (quotientEquiv (I^n) M r).injective (h n)

theorem quotient_step (n : ℕ) (v : Modulo (I^(n+1)) (Loc r M)) :
    send r (step I M n) (quotientEquiv (I^(n+1)) M r v) =
      quotientEquiv (I^n) M r (step I (Loc r M) n v) := by
  obtain ⟨w,rfl⟩ := (multiples _ _).mkQ_surjective v
  change send r (step I M n) (send r (reduce (I^(n+1)) M) w) = send r (reduce (I^n) M) w
  obtain ⟨k,x,rfl⟩ := represent r w
  rw [send_fraction,send_fraction,send_fraction]
  rfl

theorem layer_step (n : ℕ) (v : AdicCompletion I (Loc r M)) :
    send r (step I M n) (layer I r M (n+1) v) = layer I r M n v :=
  (quotient_step I r n (v.val (n+1))).trans (congrArg _ (v.prop n.le_succ))

theorem assemble (x : ∀ n, Loc r (Modulo (I^n) M)) (h : ∀ n, send r (step I M n) (x (n+1)) = x n) :
    ∃ v, ∀ n, layer I r M n v = x n := by
  let w n := (quotientEquiv (I^n) M r).symm (x n)
  have he n : quotientEquiv (I^n) M r (w n) = x n := LinearEquiv.apply_symm_apply _ _
  have hw n : step I (Loc r M) n (w (n+1)) = w n := by
    apply (quotientEquiv (I^n) M r).injective
    rw [← quotient_step,he,he,h]
  refine ⟨⟨w,?_⟩,he⟩
  intro m n hmn
  exact (eq_factor_of_eq_factor_succ (fun _ _ h => smul_mono_left (Ideal.pow_le_pow_right h))
    w (fun n => (hw n).symm) hmn).symm

end Away

end SharpPeriods.Koszul
