module

public import PeriodProj.Rings

@[expose] public section

/-!
# Restrictions between homogeneous charts and compatibility of coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} [LinearOrder ι] (A : Type*) [CommRing A] {R : Type*} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}

def widen (h : S ≤ T) : Loc p S →ₐ[A] Loc p T :=
  IsLocalization.Away.liftAlgHom (prodAt p S.val) (f := IsScalarTower.toAlgHom A R (Loc p T))
    (IsLocalization.Away.isUnit_of_dvd _ (prod_sub p h))

theorem change_incl (h : S ≤ T) (x : R) : widen A p h (incl p S x) = incl p T x :=
  IsLocalization.Away.lift_eq _ (IsLocalization.Away.isUnit_of_dvd _ (prod_sub p h)) x

theorem change_ratio (h : S ≤ T) (i j : ι) (hj : j ∈ S.val) :
    widen A p h (ratio p S i j hj) = ratio p T i j (h hj) := by
  apply (unit p T (h hj)).mul_right_cancel
  rw [clear,show coord p T j = widen A p h (coord p S j) from (change_incl _ _ _ _).symm,
    ← map_mul,clear]
  exact change_incl _ _ _ _

theorem change_mem (h : S ≤ T) : chart A p S ≤ (chart A p T).comap (widen A p h) := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i,j,hj,rfl⟩
  change widen A p h (ratio p S i j hj) ∈ chart A p T
  rw [change_ratio]
  exact (frac A p T i j (h hj)).prop

def res (h : S ≤ T) : chart A p S →ₐ[A] chart A p T :=
  ((widen A p h).comp (chart A p S).val).codRestrict _ fun x => change_mem A p h x.prop

theorem res_frac (h : S ≤ T) (i j : ι) (hj : j ∈ S.val) :
    res A p h (frac A p S i j hj) = frac A p T i j (h hj) := Subtype.ext (change_ratio A p h i j hj)

theorem res_id (x : chart A p S) : res A p le_rfl x = x := by
  refine induction A p S (P := fun y => res A p le_rfl y = y)
    (fun i j hj => res_frac A p le_rfl i j hj) (fun a => AlgHom.commutes _ a)
    (fun _ _ hx hy => ?_) (fun _ _ hx hy => ?_) x
  · rw [map_add,hx,hy]
  · rw [map_mul,hx,hy]

theorem res_comp (h : S ≤ T) (g : T ≤ U) (x : chart A p S) :
    res A p g (res A p h x) = res A p (h.trans g) x := by
  refine induction A p S (P := fun y => res A p g (res A p h y) = res A p (h.trans g) y) (fun _ _ _ => ?_) (fun a => ?_)
    (fun _ _ hx hy => ?_) (fun _ _ hx hy => ?_) x
  · rw [res_frac,res_frac,res_frac]
  · simp only [AlgHom.commutes]
  · simp only [map_add,hx,hy]
  · simp only [map_mul,hx,hy]

end SharpPeriods.Proj
