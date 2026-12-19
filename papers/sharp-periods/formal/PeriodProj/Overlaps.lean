module

public import PeriodProj.Atlas
public import PeriodProj.Annihilation

@[expose] public section

/-!
# Localization at each further projective intersection
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} [LinearOrder ι] (A : Type*) [CommRing A] {R : Type*} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}

theorem factor_eq (S T : Face ι) :
    ((atlas A p).factor S T).val * coord p S (pivot S)^T.val.card = incl p S (prodAt p T.val) := by
  change (chart A p S).val (∏ i ∈ T.val, affine A p S i) * _ = incl p S (∏ i ∈ T.val, p i)
  rw [map_prod,← prod_const,← prod_mul_distrib,map_prod]
  exact prod_congr rfl fun i _ => clear p S i _ (pivot_mem S)

theorem res_affine (h : S ≤ T) (i j : ι) (hj : j ∈ T.val) :
    res A p h (affine A p S j) * frac A p T i j hj = res A p h (affine A p S i) := by
  unfold affine
  rw [res_frac,res_frac,mul_comm,frac_mul]

theorem clear_overlap (S T : Face ι) (x : chart A p (join S T)) :
    Cleared (res A p (left S T)) ((atlas A p).factor S T) x := by
  let d := (atlas A p).factor S T
  let f := res A p (left S T)
  refine clear_ring d f (fun i j hj => ?_) x
  rcases mem_union.mp hj with h|h
  · rw [← res_frac A p (left S T) _ _ h]
    exact cleared _ _ _
  let u := ∏ a ∈ T.val.erase j, affine A p S a
  have hd : d = u * affine A p S j := (prod_erase_mul _ _ h).symm
  refine ⟨1,u * affine A p S i,?_⟩
  rw [hd,pow_one,map_mul,map_mul,mul_assoc,show f _ * frac A p (join S T) i j hj = _
    from res_affine A p (left S T) i j hj]

theorem kill_overlap (S T : Face ι) (x : chart A p S) (h : res A p (left S T) x = 0) :
    ∃ k : ℕ, (atlas A p).factor S T ^ k * x = 0 := by
  obtain ⟨k,hk⟩ := kills A p S T x.val (congrArg Subtype.val h)
  refine ⟨k,Subtype.ext ?_⟩
  change ((atlas A p).factor S T).val ^ k * x.val = 0
  apply (((unit p S (pivot_mem S)).pow T.val.card).pow k).mul_left_cancel
  rw [mul_zero,← mul_assoc,← mul_pow,mul_comm (coord _ _ _ ^ _),factor_eq,hk]

theorem localized : (atlas A p).Localized :=
  fun S T => ⟨clear_overlap A p S T,kill_overlap A p S T⟩

end SharpPeriods.Proj
