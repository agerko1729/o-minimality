module

public import PeriodProj.Numerators
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

@[expose] public section

/-!
# Comparison with Mathlib’s homogeneous localization of a graded quotient
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} (A : Type*) [CommRing A] {R : Type*} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}
  (𝒜 : ℕ → Submodule A R) [GradedRing 𝒜]

/-- A surjective standard graded presentation, degree by degree. -/
def Standard : Prop := ∀ n : ℕ, (forms ι A n).map (aeval p).toLinearMap = 𝒜 n

variable (h : Standard A p 𝒜) (S : Face ι)

include h in
omit [GradedRing 𝒜] in
theorem prod_degree : prodAt p S.val ∈ 𝒜 S.val.card := by
  rw [← h]
  refine ⟨mon A S.val,?_,?_⟩
  · change prodAt (X : ι → Poly ι A) S.val ∈ forms ι A (S.val.card : ℤ)
    simpa only [pow_one,one_mul] using prod_forms (A := A) S.val 1
  · change aeval p (mon A S.val) = prodAt p S.val
    simp [mon,prodAt]

abbrev Homogeneous := HomogeneousLocalization.Away 𝒜 (prodAt p S.val)

include h in
theorem fraction_eq (k : ℕ) (v : R) (hv : v ∈ 𝒜 (k • S.val.card)) :
    incl p S (prodAt p S.val)^k *
      (HomogeneousLocalization.Away.mk 𝒜 (prod_degree A p 𝒜 h S) k v hv).val = incl p S v := by
  rw [HomogeneousLocalization.Away.val_mk,Localization.mk_eq_mk',← map_pow]
  exact IsLocalization.mk'_spec' (Loc p S) v (Away.power (prodAt p S.val) k)

variable [LinearOrder ι]

include h in
theorem val_mem (x : Homogeneous A p 𝒜 S) : x.val ∈ chart A p S := by
  obtain ⟨k,v,hv,rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (prod_degree A p 𝒜 h S) x
  have hr : v ∈ (forms ι A (↑(k*S.val.card):ℤ)).map (aeval p).toLinearMap := by rw [h]; exact hv
  obtain ⟨r,hr,rfl⟩ := hr
  exact degree_mem A p S k r hr _ (fraction_eq A p 𝒜 h S k _ hv)

def fromHomogeneous : Homogeneous A p 𝒜 S →+* chart A p S where
  toFun x := ⟨x.val,val_mem A p 𝒜 h S x⟩
  map_zero' := Subtype.ext HomogeneousLocalization.val_zero
  map_one' := Subtype.ext HomogeneousLocalization.val_one
  map_add' x y := Subtype.ext (HomogeneousLocalization.val_add x y)
  map_mul' x y := Subtype.ext (HomogeneousLocalization.val_mul x y)

def equivalence : Homogeneous A p 𝒜 S ≃+* chart A p S :=
  RingEquiv.ofBijective (fromHomogeneous A p 𝒜 h S) ⟨by
    intro x y he
    exact HomogeneousLocalization.val_injective _ (congrArg Subtype.val he),by
    intro x
    obtain ⟨k,r,hr,he⟩ := (degree_zero A p S _).mp x.prop
    have hv : aeval p r ∈ 𝒜 (k • S.val.card) := by
      rw [← h]
      exact ⟨r,hr,rfl⟩
    refine ⟨HomogeneousLocalization.Away.mk 𝒜 (prod_degree A p 𝒜 h S) k _ hv,Subtype.ext ?_⟩
    apply (IsLocalization.Away.algebraMap_pow_isUnit (prodAt p S.val) k (S := Loc p S)).mul_left_cancel
    exact (fraction_eq A p 𝒜 h S k _ hv).trans he.symm⟩

end SharpPeriods.Proj
