module

public import PeriodHodge.Spectrum
public import PeriodGeometry.RealResidue
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section

/-!
# Integral monodromy on the unit circle

Integrality is needed only on the entire local system. Once the circle
bound has been proved on the weight quotients, Kronecker's theorem
can be applied to the characteristic polynomial before taking quotients.
-/

noncomputable section

open Matrix Module Polynomial SharpPeriods.Exponential IntermediateField
open scoped IntermediateField

namespace SharpPeriods.Hodge

variable {r : ℕ}

private theorem roots_of_norm_one {p : Polynomial ℤ} (hm : p.Monic)
    (hc : ∀ z : ℂ, aeval z p = 0 → ‖z‖ = 1) {z : ℂ} (hz : aeval z p = 0) :
    ∃ k : ℕ, k ≠ 0 ∧ z^k = 1 := by
  have hi : IsIntegral ℤ z := ⟨p, hm, hz⟩
  let K := ℚ⟮z⟯
  let x : K := AdjoinSimple.gen ℚ z
  let _ : FiniteDimensional ℚ K := adjoin.finiteDimensional hi.tower_top
  let _ : NumberField K := ⟨⟩
  have he : aeval x p = 0 := by
    let f := (algebraMap K ℂ).toIntAlgHom
    apply f.injective
    change f (aeval x p) = f 0
    rw [← aeval_algHom_apply f x p, map_zero]
    exact hz
  have hx (φ : K →+* ℂ) : ‖φ x‖ = 1 := by
    apply hc
    change aeval (φ.toIntAlgHom x) p = 0
    rw [aeval_algHom_apply, he, map_zero]
  obtain ⟨k, hk, hp⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ ⟨p, hm, he⟩ hx
  exact ⟨k, hk.ne', congrArg Subtype.val hp⟩

/-- A full lattice for a transport in any complex frame. Surjectivity
on the lattice is unnecessary. -/
def IntegralMatrix (M : Mat r) : Prop :=
  ∃ (T : Mat r) (N : Matrix (Fin r) (Fin r) ℤ),
    IsUnit T ∧ M * T = T * N.map (algebraMap ℤ ℂ)

theorem quasi_of_integral_charpoly {M : Mat r} (hc : CircleSpectrum M)
    {p : Polynomial ℤ} (hm : p.Monic) (he : M.charpoly = p.map (algebraMap ℤ ℂ)) :
    QuasiUnipotent M := by
  have h (z : ℂ) : (endo M).HasEigenvalue z ↔ aeval z p = 0 := by
    rw [Disc.eigenvalue_iff_root, he, IsRoot, eval_map, aeval_def]
  exact quasi_of_roots (fun z hz => roots_of_norm_one hm (fun a ha => hc a ((h a).mpr ha)) ((h z).mp hz))

theorem IntegralMatrix.quasi {M : Mat r} (h : IntegralMatrix M) (hc : CircleSpectrum M) :
    QuasiUnipotent M := by
  obtain ⟨T, N, hu, he⟩ := h
  have ht := (isUnit_iff_isUnit_det _).mp hu
  apply quasi_of_integral_charpoly hc N.charpoly_monic
  rw [← N.charpoly_map, ← mul_one M, ← mul_nonsing_inv T ht, ← mul_assoc, he,
    charpoly_mul_comm, ← mul_assoc, nonsing_inv_mul T ht, one_mul]

end SharpPeriods.Hodge
