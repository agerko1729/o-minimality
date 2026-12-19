module

public import PeriodSchemes.Point

@[expose] public section

/-!
# Complex points of principal localizations and clearing denominators
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

variable {R : Type} [CommRing R] [Algebra ℂ R] (d : R)

abbrev Away := Localization.Away d
def localize : R →ₐ[ℂ] Away d := IsScalarTower.toAlgHom ℂ R (Away d)
def principal : affine (Away d) ⟶ affine R := specMap (localize d)

instance : IsOpenImmersion (principal d).left :=
  inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Away d)))))

theorem principal_range : range (principal d).left = (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range _ _

def window : Set (Character R) := {x | x d ≠ 0}

def extend (x : window d) : Character (Away d) :=
  IsLocalization.Away.liftAlgHom d (isUnit_iff_ne_zero.mpr x.2)

@[simp] theorem extend_localize (x : window d) (r : R) : extend d x (localize d r) = x.val r :=
  IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr x.2) r

@[simp] theorem extend_comp (x : window d) : (extend d x).comp (localize d) = x.val :=
  AlgHom.ext (extend_localize d x)

theorem principal_fac (x : window d) : specMap (extend d x) ≫ principal d = specMap x.val := by
  rw [principal,← spec_comp,extend_comp]

theorem character_ideal (x : Character R) :
    (show PrimeSpectrum R from origin (specMap x)).asIdeal = RingHom.ker x.toRingHom := by
  change Ideal.comap x.toRingHom (IsLocalRing.maximalIdeal ℂ) = _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

theorem principal_mem (x : Character R) : origin (specMap x) ∈ range (principal d).left ↔ x ∈ window d := by
  rw [principal_range]
  change d ∉ (show PrimeSpectrum R from origin (specMap x)).asIdeal ↔ x d ≠ 0
  rw [character_ideal]
  rfl

theorem fraction (z : Away d) : ∃ k : ℕ, ∃ r : R, ∀ x : window d,
    extend d x z * x.val d ^ k = x.val r := by
  obtain ⟨k,r,h⟩ := IsLocalization.Away.surj d z
  refine ⟨k,r,fun x => ?_⟩
  rw [← extend_localize d x d,← extend_localize d x r,← map_pow,← map_mul]
  exact congrArg (extend d x) h
end SharpPeriods.Schemes
