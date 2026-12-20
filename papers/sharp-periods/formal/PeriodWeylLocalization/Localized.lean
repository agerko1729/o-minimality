module

public import PeriodWeylLocalization.Torsion
public import Mathlib.Algebra.Module.LocalizedModule.Basic

@[expose] public section

/-!
# The double quotient is the localization over the polynomial ring
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylLocalization

open SpecializationCenter AlgebraicBundleGrowth AlgebraicBundleShear WeylExtension

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
open MvPolynomial
variable (f : Poly K n)

abbrev overPoly : Module (Poly K n) M := Module.compHom M (pos P).toRingHom

def arrow :
    letI := overPoly P
    letI := overPoly (localized P f)
    M →ₗ[Poly K n] Space P f := by
  letI := overPoly P
  letI := overPoly (localized P f)
  exact { (canonical P f).toAddHom with
    map_smul' := fun g v => intertwines (u := canonical P f) (P := P) (Q := localized P f)
      (fun i w => (equivariant P f (.inl i) w).symm) g v }

/-- The arithmeticity theorem concerns Mathlib's module localization
at the powers of the actual polynomial. -/
theorem isLocalized :
    letI := overPoly P
    letI := overPoly (localized P f)
    IsLocalizedModule (Submonoid.powers f) (arrow P f) := by
  let := overPoly P
  let := overPoly (localized P f)
  have hf : IsUnit (algebraMap (Poly K n) (Module.End (Poly K n) (Space P f)) f) :=
    (Module.End.isUnit_iff _).mpr (invertible P f)
  let a (k : ℕ) : Submonoid.powers f := ⟨f^k, (Submonoid.mem_powers_iff _ _).mpr ⟨k,rfl⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp x.property
    rw [← hk,map_pow]
    exact hf.pow k
  · intro w
    obtain ⟨k,v,h⟩ := clears P f w
    refine ⟨(v,a k),?_⟩
    change pos (localized P f) (f^k) w = canonical P f v
    rwa [map_pow]
  · intro v w e
    have h : v-w ∈ (canonical P f).ker := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact e
    obtain ⟨k,hk⟩ := (in_torsion _ _).mp (kernel_le P f h)
    refine ⟨a k,?_⟩
    change pos P (f^k) v = pos P (f^k) w
    rwa [map_pow,← sub_eq_zero,← map_sub]

end SharpPeriods.WeylLocalization
