module

public import PeriodSchemes.Algebras

@[expose] public section

/-!
# Scheme maps that carry one open cover into another
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space} (p : X ⟶ affine K) (f : Y ⟶ X) (C : Cover X m)
  (q : Z ⟶ affine L) (g : W ⟶ Z) (D : Cover Z m) (u : K →ₐ[ℂ] L)

/-- A regular map of pairs over a regular change of parameters.
Each open of the second cover maps into its named open of
the first cover. -/
structure CoverMap where
  proj : Z ⟶ X
  rel : W ⟶ Y
  slot : proj ≫ p = q ≫ specMap u
  pair : g ≫ proj = rel ≫ f
  inside : ∀ i, MapsTo proj.left (D.chart i).support (C.chart i).support

namespace CoverMap

variable {p f C q g D u} (h : CoverMap p f C q g D u)
  (A : Regions C f) (B : Regions D g) (i j : Cech.Index m)

theorem lift_exists : ∃ w, w ≫ (A i).into = (B i).into ≫ h.proj := by
  apply (A i).universal
  · rintro _ ⟨z,rfl⟩
    refine (C.mem_section _ _).mpr (fun a ha => h.inside a ?_)
    exact (D.mem_section _ _).mp ((B i).inside (mem_range_self z)) a ha
  intro hr
  obtain ⟨w,hw⟩ := (B i).factors hr
  exact ⟨w ≫ h.rel,by rw [Category.assoc,← h.pair,← Category.assoc,hw]⟩

def lift := (h.lift_exists A B i).choose

theorem lift_fac : h.lift A B i ≫ (A i).into = (B i).into ≫ h.proj :=
  (h.lift_exists A B i).choose_spec

theorem lift_base :
    h.lift A B i ≫ (A i).into ≫ p = ((B i).into ≫ q) ≫ specMap u := by
  rw [← Category.assoc,lift_fac,Category.assoc,h.slot,Category.assoc]

theorem lift_arrow (hle : AlgebraicPairs.Le i j) :
    h.lift A B j ≫ A.arrow i j hle = B.arrow i j hle ≫ h.lift A B i := by
  apply A.inject
  rw [Category.assoc,Category.assoc,A.arrow_fac,lift_fac,lift_fac,← Category.assoc,B.arrow_fac]

end CoverMap
end SharpPeriods.Schemes
