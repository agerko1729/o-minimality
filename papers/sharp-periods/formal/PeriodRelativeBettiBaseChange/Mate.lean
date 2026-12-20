module

public import PeriodRelativeBettiBaseChange.Stalk

@[expose] public section

/-!
# Functoriality of transfer through inverse image and sheafification
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Rational (ModQ Sh Psh)

namespace Transfer
variable {X Y : TopCat.{0}} (f : X ⟶ Y) {P Q : Psh Y} {R S : Psh X}

theorem into_natural (a : P ⟶ Q) :
    into f P ≫ (inv f).map ((Rational.sheaf Y).map a).hom = (inv f).map a ≫ into f Q := by
  unfold into
  erw [← Functor.map_comp,← Functor.map_comp,toSheafify_naturality]

theorem identity_inv (a : P ⟶ Q) :
    (Rational.sheaf X).map ((inv f).map a) ≫ (identity f Q).inv =
      (identity f P).inv ≫ (back f).map ((Rational.sheaf Y).map a) := by
  let F := Rational.sheaf X
  let B := (Rational.sheaf Y).map a
  have he : F.map ((inv f).map B.hom) ≫ (normalize f _).inv = (normalize f _).inv ≫ (back f).map B :=
    (TopCat.Sheaf.pullbackIso ModQ f).inv.naturality B
  change F.map ((inv f).map a) ≫ F.map (into f Q) ≫ (normalize f _).inv =
    (F.map (into f P) ≫ (normalize f _).inv) ≫ _
  erw [← F.map_comp_assoc,← into_natural,F.map_comp,Category.assoc,he]
  exact (Category.assoc _ _ _).symm

private theorem since {C : Type*} [Category* C] {A B E F : C} (v : A ≅ B) (u : E ≅ F)
    (i : A ⟶ E) (j : B ⟶ F) (h : j ≫ u.inv = v.inv ≫ i) : v.hom ≫ j = i ≫ u.hom := by
  apply (cancel_mono u.inv).mp
  rw [Category.assoc,h,Iso.hom_inv_id_assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem identity_hom (a : P ⟶ Q) :
    (identity f P).hom ≫ (Rational.sheaf X).map ((inv f).map a) =
      (back f).map ((Rational.sheaf Y).map a) ≫ (identity f Q).hom := by
  exact since (identity f P) (identity f Q) _ _ (identity_inv f a)

variable (h : P ⟶ (out f).obj R) (k : Q ⟶ (out f).obj S) (a : P ⟶ Q) (b : R ⟶ S)
  (he : h ≫ (out f).map b = a ≫ k)

include he in
theorem through : mate f h ≫ b = (inv f).map a ≫ mate f k := by
  apply ((adj f).homEquiv _ _).injective
  exact ((adj f).homEquiv_naturality_right (mate f h) b).trans
    ((congrArg (· ≫ (out f).map b) (((adj f).homEquiv P R).apply_symm_apply h)).trans
    (he.trans ((congrArg (a ≫ ·) (((adj f).homEquiv Q S).apply_symm_apply k)).symm.trans
      ((adj f).homEquiv_naturality_left a (mate f k)).symm)))

include he in
theorem square : change f h ≫ (Rational.sheaf X).map b =
    (back f).map ((Rational.sheaf Y).map a) ≫ change f k := by
  unfold change
  erw [Category.assoc,← Functor.map_comp,through f h k a b he,Functor.map_comp,← Category.assoc,
    identity_hom,Category.assoc]

end Transfer

end SharpPeriods.RelativeBetti.BaseChange
