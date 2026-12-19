module

public import PeriodProj.Standard

@[expose] public section

/-!
# Restrictions agree with the maps of homogeneous localizations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} [LinearOrder ι] (A : Type*) [CommRing A] {R : Type*} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}
  (𝒜 : ℕ → Submodule A R) [GradedRing 𝒜] (h : Standard A p 𝒜)

include h in
theorem degree_finset (V : Finset ι) : prodAt p V ∈ 𝒜 V.card := by
  by_cases hv : V = ∅
  · subst V
    exact SetLike.GradedOne.one_mem
  exact prod_degree A p 𝒜 h ⟨V,hv⟩

def restriction (g : S ≤ T) : Homogeneous A p 𝒜 S →+* Homogeneous A p 𝒜 T :=
  HomogeneousLocalization.awayMap 𝒜 (degree_finset A p 𝒜 h (T.val \ S.val))
    (show prodAt p T.val = prodAt p S.val * prodAt p (T.val \ S.val) from
      (prod_sdiff (show S.val ⊆ T.val from g)).symm.trans (mul_comm _ _))

theorem natural (g : S ≤ T) (x : Homogeneous A p 𝒜 S) :
    equivalence A p 𝒜 h T (restriction A p 𝒜 h g x) = res A p g (equivalence A p 𝒜 h S x) := by
  apply Subtype.ext
  change (restriction A p 𝒜 h g x).val = widen A p g x.val
  rw [restriction,HomogeneousLocalization.val_awayMap]
  rfl

end SharpPeriods.Proj
