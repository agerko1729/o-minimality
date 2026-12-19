module

public import Mathlib.Tactic.Ring
public import PeriodKoszul.Complex
public import PeriodKoszul.Restrictions

@[expose] public section

/-!
# The augmented Čech differential on localizations at products of generators
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset

variable {ι R M : Type*} [LinearOrder ι] [CommRing R] [AddCommGroup M] [Module R M]
  (p : ι → R)

def prodAt (S : Finset ι) : R := ∏ i ∈ S, p i

theorem prod_face {S : Finset ι} {i : ι} (hi : i ∈ S) :
    prodAt p S = p i * prodAt p (S.erase i) := (mul_prod_erase _ _ hi).symm

theorem prod_sub {S T : Finset ι} (h : S ⊆ T) : prodAt p S ∣ prodAt p T :=
  ⟨prodAt p (T \ S),by unfold prodAt; rw [mul_comm,prod_sdiff h]⟩

variable (M) in
abbrev Cochains := ∀ S : Finset ι, Away.Loc (prodAt p S) M

variable (M) in
def boundary : Cochains M p →ₗ[R] Cochains M p where
  toFun x S := ∑ i ∈ S, sign S i • Away.restrict M (prod_sub p (erase_subset i S)) (x (S.erase i))
  map_add' x y := by
    funext S
    simp only [Pi.add_apply,map_add,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => zsmul_add _ _ _
  map_smul' c x := by
    funext S
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

variable (M) in
def decode (k : ℕ) : Row ι M →ₗ[R] Cochains M p where
  toFun x S := Away.fraction M (prodAt p S) k (x S)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

def advance (k : ℕ) (x : Row ι M) (S : Finset ι) := prodAt p S ^ k • x S

omit [LinearOrder ι] in
theorem decode_advance (k t : ℕ) (x : Row ι M) :
    decode M p (k+t) (advance p t x) = decode M p k x :=
  funext fun _ => Away.shift _ _ _ _

variable [Fintype ι]

def differential (k : ℕ) : Row ι M →ₗ[R] Row ι M := delta (fun i => p i ^ k)

theorem differential_advance (k t : ℕ) (x : Row ι M) :
    differential p (k+t) (advance p t x) = advance p t (differential p k x) := by
  funext S
  simp only [differential,delta_apply,advance,Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_comm (prodAt p S ^ t),smul_smul,smul_smul,prod_face p hi,pow_add,mul_pow]
  congr 2
  ring

theorem decode_commutes (k : ℕ) (x : Row ι M) :
    boundary M p (decode M p k x) = decode M p k (differential p k x) := by
  funext S
  change (∑ i ∈ S, sign S i • Away.restrict M (prod_sub p (erase_subset i S))
    (Away.fraction M (prodAt p (S.erase i)) k (x (S.erase i)))) =
    Away.fraction M (prodAt p S) k (differential p k x S)
  rw [differential,delta_apply,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_zsmul,Away.restrict_fraction _ (prod_face p hi)]

end SharpPeriods.Koszul
