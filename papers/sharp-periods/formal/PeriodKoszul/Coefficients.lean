module

public import PeriodKoszul.Cochains

@[expose] public section

/-!
# Change of coefficients on the augmented Čech complex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Finset

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (p : ι → R) (f : M →ₗ[R] N)

def push : Cochains M p →ₗ[R] Cochains N p where
  toFun v S := Away.send (prodAt p S) f (v S)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c x := funext fun S => map_smul (Away.send (prodAt p S) f) c (x S)

theorem push_surj (h : Function.Surjective f) : Function.Surjective (push p f) := by
  intro x
  choose w hw using fun S => Away.send_surj (prodAt p S) f h (x S)
  exact ⟨w,funext hw⟩

variable [LinearOrder ι]

theorem push_commutes (x : Cochains M p) :
    push p f (boundary M p x) = boundary N p (push p f x) := by
  funext S
  change Away.send _ _ (∑ i ∈ S, sign S i • Away.restrict M _ (x (S.erase i))) =
    ∑ i ∈ S, sign S i • Away.restrict N _ (Away.send _ _ (x (S.erase i)))
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul,Away.send_restrict]

end SharpPeriods.Koszul
