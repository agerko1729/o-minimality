module

public import PeriodPureSpan

@[expose] public section

/-! # The closed empty part of an absolute scheme pair -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureAtlas
open Schemes

open PureSpan
variable {X Y : Space} {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]

abbrev void (X : Space) : Space := Over.mk ((⊥ : X.left.Opens).ι ≫ X.hom)
abbrev mark (X : Space) : void X ⟶ X := Over.homMk (⊥ : X.left.Opens).ι rfl
instance (X : Space) : IsEmpty (void X).left := by
  let U : X.left.Opens := ⊥
  constructor; intro x
  have h : U.ι x ∈ U := U.range_ι.subset (mem_range_self x)
  exact h

instance (X : Space) : IsClosedImmersion (mark X).left := by
  have : IsEmpty ((⊥ : X.left.Opens) : Scheme) := inferInstanceAs (IsEmpty (void X).left)
  exact inferInstanceAs (IsClosedImmersion (⊥ : X.left.Opens).ι)

instance (X : Space) : IsOpenImmersion (mark X).left :=
  inferInstanceAs (IsOpenImmersion (⊥ : X.left.Opens).ι)

theorem smooth (p : X ⟶ affine ℂ) [Smooth p.left] : Smooth (mark X ≫ p).left :=
  inferInstanceAs (Smooth ((mark X).left ≫ p.left))

/-- The structure morphism to the complex point. -/
def structureMap (X : Space) : X ⟶ affine ℂ := Over.homMk X.hom (by
  change X.hom ≫ Spec.map (𝟙 _) = X.hom
  simp)

theorem absolute {C : Cover X 2} {b : Y ⟶ X} [IsEmpty Y.left] (T : Regions C b) (p : X ⟶ affine ℂ) :
    Absolute (T.covering p) := by
  intro i hi
  change Subsingleton (T i).ring
  obtain ⟨v,_⟩ := (T i).factors hi
  by_contra! h
  have := h
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (T i).ring) := PrimeSpectrum.nonempty_iff_nontrivial.mpr h
  exact isEmptyElim (v.left x)

end SharpPeriods.PureAtlas
