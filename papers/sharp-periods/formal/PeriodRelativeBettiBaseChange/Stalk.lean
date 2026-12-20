module

public import PeriodRelativeBettiBaseChange.Inverse
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

/-!
# The inverse image stalk isomorphism computes the map on neighborhood representatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Rational (ModQ Sh Psh)

namespace Transfer

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X)

def normalize (P : Sh Y) : (back f).obj P ≅ (Rational.sheaf X).obj ((inv f).obj P.obj) :=
  (TopCat.Sheaf.pullbackIso ModQ f).app P

def around (P : Psh Y) := shift f x P ≪≫ ph x ((inv f).obj P)

theorem around_natural {P Q : Psh Y} (a : P ⟶ Q) :
    (ev (f x)).map a ≫ (around f x Q).hom =
      (around f x P).hom ≫ (atPoint x).map ((Rational.sheaf X).map ((inv f).map a)) := by
  unfold around
  erw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,← shift_natural,Category.assoc,ph_natural,Category.assoc]

def source (P : Sh Y) : (atPoint (f x)).obj P ≅ (atPoint x).obj ((back f).obj P) :=
  around f x P.obj ≪≫ (atPoint x).mapIso (normalize f P).symm

theorem source_natural {P Q : Sh Y} (a : P ⟶ Q) :
    (atPoint (f x)).map a ≫ (source f x Q).hom = (source f x P).hom ≫ (atPoint x).map ((back f).map a) := by
  have eh : (Rational.sheaf X).map ((inv f).map a.hom) ≫ (normalize f Q).inv =
      (normalize f P).inv ≫ (back f).map a := (TopCat.Sheaf.pullbackIso ModQ f).inv.naturality a
  change (ev (f x)).map a.hom ≫ (around f x Q.obj).hom ≫ (atPoint x).map (normalize f Q).inv =
    ((around f x P.obj).hom ≫ (atPoint x).map (normalize f P).inv) ≫ (atPoint x).map ((back f).map a)
  erw [← Category.assoc,around_natural,Category.assoc,← Functor.map_comp,eh,Functor.map_comp,Category.assoc]

def stalks : atPoint (f x) ≅ back f ⋙ atPoint x := NatIso.ofComponents (source f x) (source_natural f x)

theorem source_id (P : Psh Y) :
    (ph (f x) P).hom ≫ (source f x ((Rational.sheaf Y).obj P)).hom ≫
      (atPoint x).map (identity f P).hom = (around f x P).hom := by
  let B := (Rational.sheaf Y).obj P
  let a := toSheafify (Rational.J Y) P
  let b := (Rational.sheaf X).map (into f P)
  let _ := into_iso f P
  change (ev (f x)).map a ≫ ((around f x B.obj).hom ≫ (atPoint x).map (normalize f B).inv) ≫
    (atPoint x).map ((normalize f B).hom ≫ CategoryTheory.inv b) = _
  erw [Category.assoc,← Functor.map_comp,Iso.inv_hom_id_assoc,← Category.assoc,around_natural]
  change ((around f x P).hom ≫ (atPoint x).map b) ≫ (atPoint x).map (CategoryTheory.inv b) = _
  erw [Category.assoc,← Functor.map_comp,IsIso.hom_inv_id,CategoryTheory.Functor.map_id,Category.comp_id]

theorem compute {P : Psh Y} {R : Psh X} (h : P ⟶ (out f).obj R) :
    (ph (f x) P).hom ≫ (source f x ((Rational.sheaf Y).obj P)).hom ≫ (atPoint x).map (change f h) =
      germ f h x ≫ (ph x R).hom := by
  erw [change,Functor.map_comp,← Category.assoc (source _ _ _).hom,← Category.assoc,source_id,
    around,Iso.trans_hom,Category.assoc,← ph_natural,← Category.assoc]

end Transfer

end SharpPeriods.RelativeBetti.BaseChange
