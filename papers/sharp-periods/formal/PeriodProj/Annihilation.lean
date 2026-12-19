module

public import PeriodProj.Restriction

@[expose] public section

/-!
# Torsion killed upon restriction is annihilated by a power of the extra coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} [LinearOrder ι] (A : Type*) [CommRing A] {R : Type*} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}

omit [Algebra A R] in
theorem product_dvd (S T : Face ι) : prodAt p (join S T).val ∣ prodAt p S.val * prodAt p T.val :=
  ⟨prodAt p (S.val ∩ T.val),prod_union_inter.symm⟩

theorem kills (S T : Face ι) (x : Loc p S) (h : widen A p (left S T) x = 0) :
    ∃ k : ℕ, incl p S (prodAt p T.val)^k * x = 0 := by
  let u := prodAt p S.val
  let v := prodAt p T.val
  let w := prodAt p (join S T).val
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj (prodAt p S.val) x
  have ht : incl p (join S T) y = incl p (join S T) 0 := by
    rw [← change_incl A p (left S T) y,← hy,map_mul,h,zero_mul,map_zero]
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (prodAt p (join S T).val) ht
  have hd : w^k ∣ (u*v)^k := pow_dvd_pow_of_dvd (product_dvd p S T) k
  obtain ⟨z,hz⟩ := hd
  have he : (u*v)^k * y = 0 := by rw [hz,mul_right_comm,hk,mul_zero,zero_mul]
  refine ⟨k,?_⟩
  apply (IsLocalization.Away.algebraMap_pow_isUnit (prodAt p S.val) (n+k) (S := Loc p S)).mul_left_cancel
  change incl p S u ^ (n+k) * (incl p S v ^ k * x) = _
  rw [mul_zero,show incl p S u ^ (n+k) * (incl p S v ^ k * x) =
      incl p S ((u*v)^k) * (x * incl p S u ^ n) by rw [map_pow,map_mul]; ring,
    hy,← map_mul,he,map_zero]

end SharpPeriods.Proj
