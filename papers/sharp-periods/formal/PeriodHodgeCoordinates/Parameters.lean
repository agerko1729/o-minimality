module

public import PeriodAlgebraicBundleFree.Stalks
public import PeriodRationalSections.Analytic

@[expose] public section

/-!
# The cotangent space at a complex point of an étale chart
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}
variable (x : Pt R) (t : Fin n → R)

abbrev m := RingHom.ker x
abbrev center := Variation.Coordinates.centered t x

theorem residue (v : R) : v - algebraMap ℂ R (x v) ∈ m x := by
  change x _ = 0
  simp

theorem centered (i : Fin n) : center x t i ∈ m x := residue x _

variable [Algebra.Smooth ℂ R] {d : Fin n → Derivation ℂ R R}

theorem parameters (ht : Variation.Coordinates t d) :
    m x ≤ Ideal.span (range (center x t)) ⊔ m x ^ 2 := by
  let I := m x
  let _ : I.IsPrime := RingHom.ker_isPrime x
  let S := Localization.AtPrime I
  let J := Ideal.span (range (center x t))
  have he : J.map (algebraMap R S) = I.map (algebraMap R S) := by
    rw [show J = _ from rfl,Ideal.map_span,← range_comp,IsLocalization.AtPrime.map_eq_maximalIdeal]
    exact AlgebraicBundleFree.parameters x I rfl (ht.center x) (Variation.Coordinates.vanishes x)
  intro a ha
  have hv : algebraMap R S a ∈ J.map (algebraMap R S) := he.symm ▸ Ideal.mem_map_of_mem _ ha
  obtain ⟨b,hb,h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl S J a).mp hv
  have hc : x b ≠ 0 := hb
  let c := algebraMap ℂ R (x b)⁻¹
  have hd : 1 - c * b ∈ I := by change x _ = 0; simp [c,hc]
  have hk : (1 - c * b) * a ∈ I^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hd ha
  rw [show a = c * (b * a) + (1 - c * b) * a by ring]
  exact Submodule.add_mem_sup (J.mul_mem_left c h) hk

end SharpPeriods.HodgeCoordinates
