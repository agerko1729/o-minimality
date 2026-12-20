module

public import PeriodRelativeBettiBaseChange.Bridge
public import PeriodRelativeBettiBaseChange.Transfer

@[expose] public section

/-!
# Pointwise cohomology of a comparison of presheaves of complexes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open LongExact.Snake
open Rational (Psh Sh ModQ sh transpose pointwise)

namespace Transfer
variable {X Y : TopCat.{0}} (f : X ⟶ Y)

abbrev OpenQ (X : TopCat.{0}) := (Opens X)ᵒᵖ ⥤ ModQ
abbrev next : OpenQ X ⥤ OpenQ Y := (Functor.whiskeringLeft _ _ ModQ).obj (Opens.map f).op
instance : (next f).Additive := ⟨rfl⟩
instance : PreservesFiniteLimits (next f) := ⟨fun _ _ _ => inferInstance⟩
instance : PreservesFiniteColimits (next f) := ⟨fun _ _ _ => inferInstance⟩

abbrev Data (X : TopCat.{0}) := (Opens X)ᵒᵖ ⥤ CochainComplex ModQ ℕ
abbrev loc {Y : TopCat.{0}} (U : (Opens Y)ᵒᵖ) := (CategoryTheory.evaluation _ ModQ).obj U

def sections (U : (Opens Y)ᵒᵖ) : Bridge (next f) (loc U) (loc ((Opens.map f).op.obj U)) where
  app h := h.app U
  natural _ _ _ _ he := NatTrans.congr_app he U

variable {K : Data Y} {L : Data X} (h : K ⟶ (Opens.map f).op ⋙ L)

def trans : transpose K ⟶ (lifted (next f)).obj (transpose L) where
  f i := Functor.whiskerRight h (HomologicalComplex.eval ModQ sh i)
  comm' i j _ := NatTrans.ext (funext fun U => (h.app U).comm i j)

abbrev coeff (n : ℕ) := Functor.whiskerRight h (homologyFunctor ModQ sh n)

theorem component (n : ℕ) :
    coeff f h n ≫ (next f).map (pointwise L n).hom = (pointwise K n).hom ≫ Bridge.homology (trans f h) n := by
  refine NatTrans.ext (funext fun U => ?_)
  exact (sections f U).computes (trans f h) n

end Transfer

end SharpPeriods.RelativeBetti.BaseChange
