module

public import PeriodProj.Restriction
public import PeriodProj.Image
public import PeriodSheaves.Modules

@[expose] public section

/-!
# The algebraic atlas of the standard projective opens
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} [LinearOrder ι] (A : Type*) [CommRing A] {R : Type*} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}

def affine (S : Face ι) (i : ι) : chart A p S := frac A p S i (pivot S) (pivot_mem S)

theorem affine_frac (S : Face ι) (i j : ι) (h : j ∈ S.val) :
    affine A p S j * frac A p S i j h = affine A p S i := by
  rw [mul_comm]
  exact frac_mul _ _ _ _ _ _ _ _

def atlas : Sheaves.Space A (fun S => chart A p S) where
  x := affine A p
  res := res A p
  id := fun _ x => res_id A p x
  comp := res_comp A p
  ratio := by
    intro S T h b
    rw [show affine A p S b = frac A p S b (pivot S) (pivot_mem S) from rfl,res_frac,affine_frac]
  anchor := fun S => frac_self A p S _ (pivot_mem S)
  invert := fun S i hi => frac_unit A p S _ _ hi (pivot_mem S)

theorem eval_X (S : Face ι) (i : ι) : (atlas A p).eval S (X i) = affine A p S i :=
  (atlas A p).eval_X _ _

theorem quotient : (atlas A p).Quotient := by
  intro S x
  let f := (atlas A p).eval S
  let d := mon A S.val
  have he : f d = (atlas A p).factor S S := (atlas A p).eval_prod S S
  have hv (i j : ι) (h : j ∈ S.val) : Cleared f d (frac A p S i j h) := by
    refine ⟨1,mon A (S.val.erase j) * X i,?_⟩
    have hd : d = mon A (S.val.erase j) * X j := (prod_face _ h).trans (mul_comm _ _)
    rw [pow_one,hd,map_mul,map_mul,mul_assoc,show f (X j) = _ from eval_X _ _ _ _,
      affine_frac,show f (X i) = _ from eval_X _ _ _ _]
  obtain ⟨k,y,hy⟩ := clear_ring d f hv x
  rw [he] at hy
  exact ⟨k,y,hy.symm⟩

end SharpPeriods.Proj
