module

public import PeriodRelativeBettiImage.Opens
public import Mathlib.Algebra.Homology.QuasiIso

@[expose] public section

/-!
# Testing a quasi-isomorphism of presheaf complexes on every open
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (F : A ⥤ B)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {K L : CochainComplex A ℕ} (f : K ⟶ L)

theorem exact_at (n : ℕ) :
    QuasiIsoAt ((F.mapHomologicalComplex sh).map f) n ↔ IsIso (F.map (homologyMap f n)) := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have e : homologyMap ((F.mapHomologicalComplex sh).map f) n ≫ ((L.sc n).mapHomologyIso F).hom =
      ((K.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap f n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor A sh n).map f) F
  let α : ((F.mapHomologicalComplex sh).obj K).homology n ≅ F.obj (K.homology n) := (K.sc n).mapHomologyIso F
  let β : ((F.mapHomologicalComplex sh).obj L).homology n ≅ F.obj (L.homology n) := (L.sc n).mapHomologyIso F
  change _ ≫ β.hom = α.hom ≫ _ at e
  constructor
  · intro h
    let _ := h
    exact IsIso.of_isIso_fac_left e.symm
  · intro h
    let _ := h
    exact IsIso.of_isIso_fac_right (hh := show IsIso (α.hom ≫ F.map (homologyMap f n)) from inferInstance) e

theorem exact_quasi (h : QuasiIso f) : QuasiIso ((F.mapHomologicalComplex sh).map f) := by
  let _ := h
  exact ⟨fun n => (exact_at F f n).mpr inferInstance⟩

end

variable {X : TopCat.{0}}

abbrev sections (U : Opens X) := (CategoryTheory.evaluation (Opens X)ᵒᵖ Mod).obj (op U)

abbrev on (U : Opens X) := (sections U).mapHomologicalComplex sh

theorem on_quasi {K L : CochainComplex (Psh X) ℕ} (f : K ⟶ L)
    (h : ∀ U, QuasiIso ((on U).map f)) : QuasiIso f := by
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap f n).mpr ?_⟩
  have hi (U : (Opens X)ᵒᵖ) : IsIso ((homologyMap f n).app U) :=
    (exact_at (sections U.unop) f n).mp ((quasiIso_iff _).mp (h U.unop) n)
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (homologyMap f n) hi

end SharpPeriods.RelativeBetti.Image
