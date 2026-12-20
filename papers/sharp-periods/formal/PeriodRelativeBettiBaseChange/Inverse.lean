module

public import PeriodRelativeBettiBaseChange.Transfer

@[expose] public section

/-!
# Sheaf inverse image and sheafification of a base change map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Rational (ModQ Sh Psh)

namespace Transfer

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {P Q : Psh Y} {R : Psh X} (a : P ⟶ Q)

theorem unit_mate (P : Psh Y) : mate f ((adj f).unit.app P) = 𝟙 _ := by
  apply ((adj f).homEquiv P _).injective
  erw [mate,Equiv.apply_symm_apply,Adjunction.homEquiv_unit,CategoryTheory.Functor.map_id,Category.comp_id]

theorem unit_germ (P : Psh Y) (x : X) : germ f ((adj f).unit.app P) x = (shift f x P).hom := by
  rw [germ,unit_mate,CategoryTheory.Functor.map_id,Category.comp_id]
  rfl

theorem shift_natural (x : X) :
    (shift f x P).hom ≫ (ev x).map ((inv f).map a) = (ev (f x)).map a ≫ (shift f x Q).hom := by
  rw [← unit_germ,← unit_germ]
  exact natural f _ x _ a ((inv f).map a) ((adj f).unit.naturality a).symm

theorem sheaf_iso {U V : Psh X} (g : U ⟶ V) (h : ∀ x : X, IsIso ((ev x).map g)) :
    IsIso ((Rational.sheaf X).map g) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (X := X) _).mpr
  intro x
  let _ := h x
  exact IsIso.of_isIso_fac_left (hh := show IsIso ((ev x).map g ≫ (ph x V).hom) from inferInstance)
    (ph_natural x g).symm

def into (P : Psh Y) := (inv f).map (toSheafify (Rational.J Y) P)

theorem into_iso (P : Psh Y) : IsIso ((Rational.sheaf X).map (into f P)) := by
  apply sheaf_iso
  intro x
  let _ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (f x) ModQ P
  let Q := ((Rational.sheaf Y).obj P).obj
  have ht : IsIso ((ev (f x)).map (toSheafify (Rational.J Y) P) ≫ (shift f x Q).hom) := by infer_instance
  exact IsIso.of_isIso_fac_left (hh := ht) (shift_natural f (toSheafify (Rational.J Y) P) x)

def identity (P : Psh Y) :
    (back f).obj ((Rational.sheaf Y).obj P) ≅ (Rational.sheaf X).obj ((inv f).obj P) := by
  let _ := into_iso f P
  exact (TopCat.Sheaf.pullbackIso ModQ f).app _ ≪≫ (asIso ((Rational.sheaf X).map (into f P))).symm

variable (h : P ⟶ (out f).obj R)

def change : (back f).obj ((Rational.sheaf Y).obj P) ⟶ (Rational.sheaf X).obj R :=
  (identity f P).hom ≫ (Rational.sheaf X).map (mate f h)

theorem iso (hg : ∀ x, IsIso (germ f h x)) : IsIso (change f h) := by
  have hh : IsIso ((Rational.sheaf X).map (mate f h)) := sheaf_iso _ fun x =>
    IsIso.of_isIso_fac_left (hh := hg x) (show (shift f x P).hom ≫ _ = germ f h x from rfl)
  exact (identity f P ≪≫ @asIso _ _ _ _ _ hh).isIso_hom

end Transfer

end SharpPeriods.RelativeBetti.BaseChange
