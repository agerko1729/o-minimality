module

public import PeriodNearby.Lattice
public import PeriodGeometry.Twist

@[expose] public section

/-!
# Comparing the pole criterion with a full lattice over a discrete valuation ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice IsLocalRing IsDiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {r : ℕ} (P : Submodule R (Row K r)) {t : R}

theorem span_of_full (ht : t ≠ 0) (h : Full t P) : Submodule.span K (P : Set (Row K r)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨k,hk⟩ := h x
  let a := algebraMap R K (t^k)
  have ha : a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (pow_ne_zero _ ht)
  have he : a • x = t^k • x := IsScalarTower.algebraMap_smul K _ _
  have hh : a • x ∈ Submodule.span K (P : Set (Row K r)) := by rw [he]; exact Submodule.subset_span hk
  simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using Submodule.smul_mem _ a⁻¹ hh

theorem full_of_span [IsDiscreteValuationRing R] (ht : Irreducible t)
    (h : Submodule.span K (P : Set (Row K r)) = ⊤) : Full t P := by
  intro x
  obtain ⟨c,hc,hh⟩ := integral_multiple P (show x ∈ Submodule.span K (P : Set _) by rw [h]; trivial)
  obtain ⟨k,u,rfl⟩ := eq_unit_mul_pow_irreducible hc ht
  refine ⟨k,?_⟩
  rw [mul_smul] at hh
  have hz := P.smul_mem (↑u⁻¹ : R) hh
  rwa [smul_smul,Units.inv_mul,one_smul] at hz

omit [IsDomain R] in
theorem punctured (ht : t ≠ 0) : Function.Bijective (fun x : Row K r => t • x) := by
  let a := algebraMap R K t
  have ha : a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ht
  have he (x : Row K r) : t • x = a • x := (IsScalarTower.algebraMap_smul K _ _).symm
  simp only [he]
  constructor
  · intro x y h
    simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using congrArg (a⁻¹ • ·) h
  · exact fun x => ⟨a⁻¹ • x,by simp only [smul_smul,mul_inv_cancel₀ ha,one_smul]⟩

end SharpPeriods.Nearby
