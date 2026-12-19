module

public import PeriodProj.Degree

@[expose] public section

/-!
# The ratio algebra is exactly the algebra of degree-zero fractions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} [LinearOrder ι] (A : Type*) [CommRing A] {R : Type*} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}

def Represented (S : Face ι) (x : Loc p S) : Prop :=
  ∃ k : ℕ, ∃ r ∈ forms ι A (↑(k*S.val.card):ℤ),
    incl p S (prodAt p S.val)^k * x = pulled A p S r

omit [LinearOrder ι] in
theorem pulled_mon (S : Face ι) (T : Finset ι) :
    pulled A p S (mon A T) = incl p S (prodAt p T) := by
  change incl p S (aeval p (mon A T)) = _
  simp [mon,prodAt]

omit [LinearOrder ι] in
theorem represented_mul {x y : Loc p S} (hx : Represented A p S x) (hy : Represented A p S y) :
    Represented A p S (x*y) := by
  obtain ⟨i,r,hr,he⟩ := hx
  obtain ⟨j,t,ht,hf⟩ := hy
  refine ⟨i+j,r*t,?_,?_⟩
  · rw [add_mul,Nat.cast_add]
    exact forms_mul hr ht
  rw [map_mul,← he,← hf,pow_add]
  ring

omit [LinearOrder ι] in
theorem represented_add {x y : Loc p S} (hx : Represented A p S x) (hy : Represented A p S y) :
    Represented A p S (x+y) := by
  obtain ⟨i,r,hr,he⟩ := hx
  obtain ⟨j,t,ht,hf⟩ := hy
  refine ⟨i+j,r*mon A S.val^j + mon A S.val^i*t,?_,?_⟩
  · rw [add_mul,Nat.cast_add]
    exact Submodule.add_mem _ (forms_mul hr (prod_forms _ _)) (forms_mul (prod_forms _ _) ht)
  rw [map_add,map_mul,map_mul,map_pow,map_pow,pulled_mon,← he,← hf,pow_add]
  ring

theorem represented_ratio (S : Face ι) (i j : ι) (h : j ∈ S.val) : Represented A p S (ratio p S i j h) := by
  let u := mon A (S.val.erase j)
  refine ⟨1,u * X i,?_,?_⟩
  · have hm := forms_mul (prod_forms (A := A) (S.val.erase j) 1) (var_forms i 1)
    simpa only [pow_one,one_mul,← Nat.cast_add,card_erase_add_one h] using hm
  rw [pow_one,congrArg (incl p S) (prod_face p h),map_mul,map_mul,show pulled A p S u = _ from pulled_mon _ _ _ _]
  have he : pulled A p S (X i) = coord p S i := by
    change incl p S (aeval p (X i)) = _
    rw [aeval_X]
  rw [he,← clear p S i j h]
  ring

theorem degree_zero (S : Face ι) (x : Loc p S) :
    x ∈ chart A p S ↔ Represented A p S x := by
  refine ⟨fun h => ?_,fun ⟨k,r,hr,he⟩ => degree_mem A p S k r hr x he⟩
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i,j,h,rfl⟩ := h
    exact represented_ratio _ _ _ _ _ _
  | algebraMap a =>
    refine ⟨0,C a,?_,?_⟩
    · simp only [zero_mul,forms_nat]
      exact isHomogeneous_C _ _
    · rw [pow_zero,one_mul,← algebraMap_eq,AlgHom.commutes]
  | add _ _ _ _ h₁ h₂ => exact represented_add A p h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact represented_mul A p h₁ h₂

end SharpPeriods.Proj
