module

public import PeriodKoszul.Layers
public import PeriodKoszul.Coefficients

@[expose] public section

/-!
# The augmented Čech differential on adically completed sections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Finset

variable {ι R : Type*} [CommRing R] (I : Ideal R)
  (M : Type*) [AddCommGroup M] [Module R M] (p : ι → R)

abbrev Formal := ∀ S : Finset ι, AdicCompletion I (Away.Loc (prodAt p S) M)

def layers (n : ℕ) : Formal I M p →ₗ[R] Cochains (Modulo (I^n) M) p where
  toFun v S := Away.layer I (prodAt p S) M n (v S)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c x := funext fun S => map_smul (Away.layer I (prodAt p S) M n) c (x S)

theorem layers_ext {v w : Formal I M p} (h : ∀ n, layers I M p n v = layers I M p n w) :
    v = w := funext fun S => Away.layer_ext I _ fun n => congrFun (h n) S

theorem layers_step (v : Formal I M p) (n : ℕ) :
    push p (Away.step I M n) (layers I M p (n+1) v) = layers I M p n v :=
  funext fun _ => Away.layer_step I _ n _

theorem layers_glue (x : ∀ n, Cochains (Modulo (I^n) M) p)
    (h : ∀ n, push p (Away.step I M n) (x (n+1)) = x n) :
    ∃ v, ∀ n, layers I M p n v = x n := by
  choose w hw using fun S => Away.assemble I (prodAt p S) (fun n => x n S) (fun n => congrFun (h n) S)
  exact ⟨w,fun n => funext fun S => hw S n⟩

theorem layer_restrict {r s : R} (h : r ∣ s) (x : AdicCompletion I (Away.Loc r M)) (n : ℕ) :
    Away.layer I s M n (AdicCompletion.map I (Away.restrict M h) x) =
      Away.restrict (Modulo (I^n) M) h (Away.layer I r M n x) := by
  change Away.quotientEquiv _ M s ((AdicCompletion.map I (Away.restrict M h) x).val n) =
    Away.restrict _ h (Away.quotientEquiv _ M r (x.val n))
  rw [AdicCompletion.map_val_apply]
  obtain ⟨y,hy⟩ := (multiples _ _).mkQ_surjective (x.val n)
  rw [← hy]
  exact Away.send_restrict h (reduce (I^n) M) y

variable [LinearOrder ι]

def completed : Formal I M p →ₗ[AdicCompletion I R] Formal I M p where
  toFun x S := ∑ i ∈ S, sign S i • AdicCompletion.map I
    (Away.restrict M (prod_sub p (erase_subset i S))) (x (S.erase i))
  map_add' x y := by
    funext S
    simp only [Pi.add_apply,map_add,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => zsmul_add _ _ _
  map_smul' c x := by
    funext S
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem completed_layer (n : ℕ) (v : Formal I M p) :
    layers I M p n (completed I M p v) = boundary _ p (layers I M p n v) := by
  funext S
  change Away.layer _ _ _ _ (∑ i ∈ S, sign S i • AdicCompletion.map I
    (Away.restrict M _) (v (S.erase i))) = ∑ i ∈ S, sign S i • Away.restrict _ _
    (Away.layer _ _ _ _ (v (S.erase i)))
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul,layer_restrict]

end SharpPeriods.Koszul
