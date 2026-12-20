module

public import PeriodRelativeBettiBaseChange.Germs
public import Mathlib.Topology.Sheaves.Functors

@[expose] public section

/-!
# Maps on inverse images of sheaves detected on neighborhood representatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Rational (ModQ Sh Psh)
open TopCat.Presheaf (stalkFunctor)

namespace Transfer

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
abbrev out := TopCat.Presheaf.pushforward ModQ f
abbrev inv := TopCat.Presheaf.pullback ModQ f
abbrev adj := TopCat.Presheaf.pullbackPushforwardAdjunction ModQ f
abbrev back := TopCat.Sheaf.pullback ModQ f
abbrev ev {X : TopCat.{0}} (x : X) := stalkFunctor ModQ x
abbrev atPoint {X : TopCat.{0}} (x : X) := Rational.inc X ⋙ ev x

variable {P : Psh Y} {R : Psh X} (h : P ⟶ (out f).obj R) (x : X)

def mate : (inv f).obj P ⟶ R := ((adj f).homEquiv _ _).symm h

theorem factors : (adj f).unit.app P ≫ (out f).map (mate f h) = h := by
  exact ((adj f).homEquiv_unit _ _ _).symm.trans (((adj f).homEquiv _ _).apply_symm_apply h)

def shift (P : Psh Y) : (ev (f x)).obj P ≅ (ev x).obj ((inv f).obj P) :=
  TopCat.Presheaf.stalkPullbackIso _ _ _ _

def germ : (ev (f x)).obj P ⟶ (ev x).obj R := (shift f x P).hom ≫ (ev x).map (mate f h)

theorem evaluate (U : Opens Y) (hx : f x ∈ U) (z : P.obj (op U)) :
    germ f h x (P.germ U (f x) hx z) = R.germ ((Opens.map f).obj U) x hx (h.app (op U) z) := by
  let V := (Opens.map f).obj U
  have a := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkPullbackHom ModQ f P x U hx) z
  have b := TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx (mate f h) (((adj f).unit.app P).app (op U) z)
  have c := ConcreteCategory.congr_hom (NatTrans.congr_app (factors f h) (op U)) z
  exact (congrArg ((ev x).map (mate f h)) a).trans (b.trans (congrArg (R.germ V x hx) c))

theorem natural {P' : Psh Y} {R' : Psh X} (h' : P' ⟶ (out f).obj R')
    (a : P ⟶ P') (b : R ⟶ R') (he : h ≫ (out f).map b = a ≫ h') :
    germ f h x ≫ (ev x).map b = (ev (f x)).map a ≫ germ f h' x := by
  ext z
  obtain ⟨U,hx,w,rfl⟩ := P.exists_germ_eq z
  let V := (Opens.map f).obj U
  change (ev x).map b (germ f h x (P.germ U (f x) hx w)) = germ f h' x ((ev (f x)).map a (P.germ U (f x) hx w))
  erw [evaluate,TopCat.Presheaf.stalkFunctor_map_germ_apply,TopCat.Presheaf.stalkFunctor_map_germ_apply,evaluate]
  exact congrArg (R'.germ V x hx) (ConcreteCategory.congr_hom (NatTrans.congr_app he (op U)) w)

def ph {T : TopCat.{0}} (x : T) (P : Psh T) :
    (ev x).obj P ≅ (atPoint x).obj ((Rational.sheaf T).obj P) := by
  let _ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x ModQ P
  exact asIso ((ev x).map (toSheafify (Rational.J T) P))

theorem ph_natural {T : TopCat.{0}} (x : T) {P R : Psh T} (a : P ⟶ R) :
    (ev x).map a ≫ (ph x R).hom = (ph x P).hom ≫ (atPoint x).map ((Rational.sheaf T).map a) := by
  change (ev x).map a ≫ (ev x).map _ = (ev x).map _ ≫ (ev x).map _
  rw [← Functor.map_comp,← Functor.map_comp,toSheafify_naturality]
  rfl

end Transfer

end SharpPeriods.RelativeBetti.BaseChange
