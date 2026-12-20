module

public import PeriodPureCech.Period
public import PeriodPureCech.Point

@[expose] public section

/-! # Perfect integration for smooth pairs over a point -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureCech
open AlgebraicBundleCech PureForms Schemes CoverIndependence
variable {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m} {b : Y ⟶ X}
  (T : Regions C b) (V : Regions D b)
  (p : X ⟶ affine ℂ) (E : AffineRings.Layout (T.covering p).cochains) (k : ℕ)
  [Mono b.left] [Smooth p.left] [Smooth (b ≫ p).left]

theorem complex_smooth (i : Cech.Index l) : Algebra.Smooth ℂ ((diagram T p).R i) := by
  let S := diagram T p
  have e : S.base i = S.complex i := (Algebra.algebra_ext (S.complex i) (S.base i)
    (@IsScalarTower.algebraMap_apply ℂ ℂ _ _ _ _ _ (S.base i) (S.complex i) (S.tower i))).symm
  change @Algebra.Smooth ℂ _ _ _ (S.complex i)
  rw [←e]
  exact AlgebraicBundleSmooth.region p b T i

def integration : (diagram T p).H k ≃ₗ[ℂ] Dual (b:=b) p k idPoint := by
  have : ∀i,Algebra.Smooth ℂ ((diagram T p).R i) := complex_smooth T p
  exact LinearEquiv.ofBijective (pairing T p E k idPoint)
    ((LinearMap.dualMap_bijective_iff.mpr (linear T p E k idPoint).symm.bijective).comp
      (perfect (diagram T p) (presentation _ E) k))

theorem detects (j : ℤ) (v : (diagram T p).H k) :
    integration T p E k v ∈ betti T p E k idPoint j ↔ v ∈ F (diagram T p) k j := by
  constructor
  · rintro ⟨u,hu,h⟩
    rw [←(integration T p E k).injective h]; exact hu
  exact fun h => ⟨v,h,rfl⟩

theorem full {j : ℤ} (h : j ≤ 0) : betti T p E k idPoint j = ⊤ := by
  rw [betti,exhaustive _ _ h,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (integration T p E k).surjective

end SharpPeriods.PureCech
