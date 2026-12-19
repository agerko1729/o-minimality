module

public import PeriodKoszul.Cochains
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Lifting Čech cocycles to a finite Koszul stage
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
  (p : ι → R)

theorem uniform_nat {J : Type*} [Fintype J] (a : J → ℕ) : ∃ n, ∀ j, a j ≤ n :=
  ⟨Finset.univ.sup a,fun j => Finset.le_sup (f := a) (Finset.mem_univ j)⟩

theorem numerator (v : Cochains M p) : ∃ k x, decode M p k x = v := by
  choose n y hy using fun S => Away.represent (prodAt p S) (v S)
  obtain ⟨k,hk⟩ := uniform_nat n
  refine ⟨k,fun S => prodAt p S ^ (k - n S) • y S,funext fun S => ?_⟩
  change Away.fraction M (prodAt p S) k (prodAt p S ^ (k - n S) • y S) = v S
  simpa only [Nat.add_sub_of_le (hk S)] using (Away.shift (prodAt p S) (n S) (k-n S) (y S)).trans (hy S)

theorem torsion {x : Row ι M} {k : ℕ} (h : decode M p k x = 0) :
    ∃ t, advance p t x = 0 := by
  have hz (S : Finset ι) : Away.unit M (prodAt p S) (x S) = 0 := by
    have he : Away.fraction M (prodAt p S) k (x S) = 0 := congrFun h S
    rw [← Away.clear _ k,he,smul_zero]
  choose n hn using fun S => Away.vanish (prodAt p S) (hz S)
  obtain ⟨t,ht⟩ := uniform_nat n
  refine ⟨t,funext fun S => ?_⟩
  change prodAt p S ^ t • x S = 0
  rw [← Nat.sub_add_cancel (ht S),pow_add,mul_smul,hn S,smul_zero]

variable [LinearOrder ι]

theorem boundary_square (v : Cochains M p) : boundary M p (boundary M p v) = 0 := by
  obtain ⟨k,x,rfl⟩ := numerator p v
  rw [decode_commutes,decode_commutes,differential,square,map_zero]

theorem lift_cycle {v : Cochains M p} (hv : boundary M p v = 0) :
    ∃ k x, decode M p k x = v ∧ differential p k x = 0 := by
  obtain ⟨n,y,hy⟩ := numerator p v
  have hd : decode M p n (differential p n y) = 0 := by rw [← decode_commutes,hy,hv]
  obtain ⟨k,hk⟩ := torsion p hd
  exact ⟨n+k,advance p k y,(decode_advance p n k y).trans hy,(differential_advance p n k y).trans hk⟩

end SharpPeriods.Koszul
