module

public import PeriodRelativeBettiImage.Exact
public import PeriodDerivedImage.Positive

@[expose] public section

/-!
# Sheafification of a pointwise cochain comparison
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

variable (X : TopCat.{0})

abbrev inc := sheafToPresheaf (J X) Mod
abbrev sheafN := (sheafify X).mapHomologicalComplex sh
abbrev incN := (inc X).mapHomologicalComplex sh

variable {X} (K : CochainComplex (Psh X) ℕ) (L : CochainComplex (Sh X) ℕ)

def into : K ⟶ (incN X).obj ((sheafN X).obj K) where
  f n := toSheafify (J X) (K.X n)
  comm' i j _ := (toSheafify_naturality (J X) (K.d i j)).symm

def back : (sheafN X).obj ((incN X).obj L) ≅ L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (asIso (sheafificationAdjunction (J X) Mod).counit).app (L.X n))
    (fun _ _ _ => ((sheafificationAdjunction (J X) Mod).counit.naturality _).symm)

variable {K L}

def lift (f : K ⟶ (incN X).obj L) : (sheafN X).obj K ⟶ L :=
  (sheafN X).map f ≫ (back L).hom

theorem iso_quasi {A : Type*} [Category* A] [Abelian A] {C D : CochainComplex A ℕ}
    (e : C ≅ D) : QuasiIso e.hom :=
  quasiIso_of_isIso e.hom

theorem quasi_lift (f : K ⟶ (incN X).obj L) (h : QuasiIso f) : QuasiIso (lift f) := by
  let _ : QuasiIso ((sheafN X).map f) := exact_quasi (sheafify X) f h
  have hb : QuasiIso (back L).hom := iso_quasi (back L)
  exact quasiIso_comp ((sheafN X).map f) (back L).hom (hφ' := hb)

variable {S : TopCat.{0}} (p : X ⟶ S)

abbrev direct := TopCat.Presheaf.pushforward Mod p
instance : (direct p).Additive := ⟨rfl⟩
abbrev directN := (direct p).mapHomologicalComplex sh

def directMap (f : K ⟶ (incN X).obj L) :
    (directN p).obj K ⟶ (incN S).obj ((DerivedImage.onNat p).obj L) :=
  (directN p).map f

/-- Sheafifying on the base after pushing forward a comparison
which is a quasi-isomorphism on every open. -/
theorem quasi_direct (f : K ⟶ (incN X).obj L) (h : ∀ U, QuasiIso ((on U).map f)) :
    QuasiIso (lift (directMap p f)) :=
  quasi_lift _ (on_quasi _ (fun U => h ((Opens.map p).obj U)))

end SharpPeriods.RelativeBetti.Image
