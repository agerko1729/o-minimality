module

public import PeriodProj.Homogeneous
public import PeriodCoherent.Projection

@[expose] public section

/-!
# A set of algebra generators of degree one gives a standard graded presentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} (A : Type*) [CommRing A] {R : Type*} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}
  (𝒜 : ℕ → Submodule A R) [GradedRing 𝒜] (h : ∀ i, p i ∈ 𝒜 1)

include h in
theorem mono_degree (t : ι →₀ ℕ) (a : A) : aeval p (monomial t a) ∈ 𝒜 t.degree := by
  classical
  rw [aeval_monomial,← Algebra.smul_def]
  apply Submodule.smul_mem
  change (∏ i ∈ t.support, p i ^ t i) ∈ 𝒜 (∑ i ∈ t.support, t i)
  have he (s : Finset ι) : (∏ i ∈ s, p i ^ t i) ∈ 𝒜 (∑ i ∈ s, t i) := by
    induction s using Finset.induction_on with
    | empty => exact SetLike.GradedOne.one_mem
    | insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi]
      refine SetLike.GradedMul.mul_mem ?_ ih
      simpa using SetLike.pow_mem_graded (t i) (h i)
  exact he t.support

include h in
theorem eval_proj (n : ℕ) (r : Poly ι A) : GradedRing.proj 𝒜 n (aeval p r) = aeval p (cut (n:ℤ) r) := by
  induction r using MvPolynomial.induction_on' with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | monomial u a =>
    have hu := mono_degree A p 𝒜 h u a
    have hm : monomial u a ∈ forms ι A (u.degree:ℤ) := by
      rw [forms_nat]
      exact isHomogeneous_monomial _ rfl
    rw [GradedRing.proj_apply,cut_on hm]
    by_cases he : u.degree = n
    · rw [he] at hu
      rw [ite_eq_left (show (u.degree:ℤ) = n by omega),DirectSum.decompose_of_mem_same 𝒜 hu]
    · rw [ite_eq_right (show (u.degree:ℤ) ≠ n by omega),map_zero,DirectSum.decompose_of_mem_ne 𝒜 hu he]

include h in
theorem standard (hs : Function.Surjective (aeval p : Poly ι A →ₐ[A] R)) : Standard A p 𝒜 := by
  intro n
  refine le_antisymm ?_ ?_
  · rintro _ ⟨r,hr,rfl⟩
    change aeval p r ∈ 𝒜 n
    rw [← cut_self hr,← eval_proj A p 𝒜 h,GradedRing.proj_apply]
    exact (DirectSum.decompose 𝒜 _ n).prop
  · intro x hx
    obtain ⟨r,rfl⟩ := hs x
    refine ⟨cut (n:ℤ) r,cut_mem _ _,?_⟩
    change aeval p (cut (n:ℤ) r) = aeval p r
    rw [← eval_proj A p 𝒜 h,GradedRing.proj_apply,DirectSum.decompose_of_mem_same 𝒜 hx]

end SharpPeriods.Proj
