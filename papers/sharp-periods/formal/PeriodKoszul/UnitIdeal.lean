module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-!
# A partition of unity on every infinitesimal thickening
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Finset

variable {ι R : Type*} [Fintype ι] [CommRing R] (p : ι → R) (I : Ideal R)

omit [Fintype ι] in
theorem power_cover (h : Ideal.span (Set.range p) ⊔ I = ⊤) (k b : ℕ) :
    Ideal.span (Set.range fun i => p i ^ k) ⊔ I ^ b = ⊤ := by
  let J := Ideal.span (Set.range fun i => p i ^ k) ⊔ I ^ b
  have h₁ : Ideal.span (Set.range p) ≤ J.radical := by
    refine Ideal.span_le.mpr ?_
    rintro r ⟨i,rfl⟩
    refine Ideal.mem_radical_iff.mpr ⟨k,?_⟩
    exact (show Ideal.span _ ≤ J from le_sup_left) (Ideal.subset_span ⟨i,rfl⟩)
  have h₂ : I ≤ J.radical := by
    intro x hx
    exact Ideal.mem_radical_iff.mpr ⟨b,(show I ^ b ≤ J from le_sup_right) (Ideal.pow_mem_pow hx b)⟩
  have ht : ⊤ ≤ J.radical := h ▸ sup_le h₁ h₂
  obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp (ht (show (1:R) ∈ ⊤ by trivial))
  exact Ideal.eq_top_of_isUnit_mem J hm (isUnit_one.pow m)

theorem partition (h : Ideal.span (Set.range p) ⊔ I = ⊤) (k b : ℕ) :
    ∃ t : ι → R, 1 - ∑ i, t i * p i ^ k ∈ I ^ b := by
  have hi : (1:R) ∈ Ideal.span (Set.range fun i => p i ^ k) ⊔ I ^ b := by
    rw [power_cover p I h]
    trivial
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hi
  obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
  refine ⟨t,?_⟩
  change ∑ i, t i * p i ^ k = x at ht
  rwa [ht,← he,add_sub_cancel_left]

end SharpPeriods.Koszul
