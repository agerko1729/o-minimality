module

public import PeriodRationalHodge.Grade

@[expose] public section

/-!
# Rational points of a subquotient are exactly fractions of its induced lattice
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}

def fractions (L : Set V) := {v | ∃ n : ℕ, 0 < n ∧ n • v ∈ L}

omit [Module ℂ V] in
theorem integral (L : Set V) : L ⊆ fractions L := fun _ h => ⟨1,by decide,by simpa using h⟩

theorem frac_image (f : V →ₗ[ℂ] W) (L : Set V) : fractions (f '' L) = f '' fractions L := by
  ext x
  constructor
  · rintro ⟨n,h,v,hv,he⟩
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
    refine ⟨(n : ℂ)⁻¹ • v,⟨n,h,?_⟩,?_⟩
    · rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_inv_cancel₀ hn,one_smul]; exact hv
    rw [map_smul,he,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rintro ⟨v,⟨n,h,hv⟩,rfl⟩
  exact ⟨n,h,n • v,hv,map_nsmul f n v⟩

theorem frac_within (U : Submodule ℂ V) (L : Set V) : fractions (within L U) = within (fractions L) U := rfl

theorem frac_grade (U T : Submodule ℂ V) (L : Set V) :
    fractions (graded U T L) = graded U T (fractions L) := by rw [graded,frac_image,frac_within]

theorem span_fractions (L : Set V) : Submodule.span ℂ (fractions L) = Submodule.span ℂ L := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (integral L))
  rintro v ⟨n,h,hv⟩
  have he : (n : ℂ) • v ∈ Submodule.span ℂ L := by rw [Nat.cast_smul_eq_nsmul]; exact Submodule.subset_span hv
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr h.ne')).mp he

theorem rational_iff (U : Submodule ℂ V) (L : Set V) : Rational L U ↔ Rational (fractions L) U := by
  unfold Rational
  rw [← frac_within,span_fractions]

end SharpPeriods.RationalHodge
