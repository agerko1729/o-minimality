module

public import PeriodRelativeBettiBaseChange.Mate
public import PeriodRelativeBettiBaseChange.Component
public import PeriodRelativeBettiBaseChange.Exact
public import PeriodRelativeBettiBaseChange.Compose

@[expose] public section

/-!
# Pullback on the sheafified singular cochains gives the prescribed pullback on higher cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open LongExact.Snake
open Rational (ModQ sh transpose pointwise)

namespace Transfer
variable {X Y : TopCat.{0}} (f : X ⟶ Y)

abbrev SObj (X : TopCat.{0}) := CategoryTheory.Sheaf (Rational.J X) ModQ
abbrev ret : SObj Y ⥤ SObj X := back f
instance : (ret f).Additive := inferInstanceAs (back f).Additive
instance : PreservesFiniteLimits (ret f) := inferInstanceAs (PreservesFiniteLimits (back f))
instance : PreservesFiniteColimits (ret f) := inferInstanceAs (PreservesFiniteColimits (back f))

abbrev near := Rational.sheaf Y ⋙ ret f

def pass : Bridge (next f) (near f) (Rational.sheaf X) where
  app h := change f h
  natural h k a b he := square f h k a b he

variable {K : Data Y} {L : Data X} (h : K ⟶ (Opens.map f).op ⋙ L)

abbrev resolution {Y : TopCat.{0}} (K : Data Y) := (Rational.sheafN Y).obj (transpose K)

def pullMap : (lifted (ret f)).obj (resolution K) ⟶ resolution L :=
  (pass f).chain (trans f h)

def identify {Y : TopCat.{0}} (K : Data Y) (n : ℕ) :
    (resolution K).homology n ≅ (Rational.sheaf Y).obj (K ⋙ homologyFunctor ModQ sh n) :=
  via (Rational.sheaf Y) (transpose K) n ≪≫ (Rational.sheaf Y).mapIso (pointwise K n).symm

theorem raw_groups (n : ℕ) :
    homologyMap (pullMap f h) n ≫ (via (Rational.sheaf X) (transpose L) n).hom =
      (via (ret f) (resolution K) n).hom ≫ (ret f).map (via (Rational.sheaf Y) (transpose K) n).hom ≫
        (pass f).app (Bridge.homology (trans f h) n) := by
  have e := (pass f).computes (trans f h) n
  rw [Bridge.twice,Iso.trans_hom,Category.assoc] at e
  exact e

private theorem join_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B E : C} {P Q R S : D} {a : A ⟶ B} {b : B ⟶ E}
    {i : P ⟶ Q} {j : Q ⟶ R} {k : R ⟶ S} {u : P ⟶ F.obj A} {v : F.obj B ⟶ R} {w : F.obj E ⟶ S}
    (h : i ≫ j = u ≫ F.map a ≫ v) (t : v ≫ k = F.map b ≫ w) :
    i ≫ j ≫ k = u ≫ F.map (a ≫ b) ≫ w := by
  rw [← Category.assoc,h,Category.assoc,Category.assoc,t,F.map_comp,Category.assoc]

theorem sheaf_groups (n : ℕ) :
    homologyMap (pullMap f h) n ≫ (identify L n).hom =
      (via (ret f) (resolution K) n).hom ≫ (ret f).map (identify K n).hom ≫ (pass f).app (Q := L ⋙ homologyFunctor ModQ sh n) (coeff f h n) := by
  have ee : Bridge.homology (trans f h) n ≫ (next f).map (pointwise L n).inv =
      (pointwise K n).inv ≫ coeff f h n := by
    apply (Iso.eq_inv_comp _).mpr
    erw [← Category.assoc,← component,Category.assoc,← Functor.map_comp,Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.comp_id]
  have e := (pass f).natural _ _ _ _ ee
  exact join_eq (ret f) (b := (Rational.sheaf Y).map (pointwise K n).inv) (raw_groups f h n) e

end Transfer

end SharpPeriods.RelativeBetti.BaseChange
