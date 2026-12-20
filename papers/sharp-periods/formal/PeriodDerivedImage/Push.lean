module

public import PeriodDerivedImage.Quasi
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

@[expose] public section

/-!
# Computing the bounded below derived direct image
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

variable {X Y : TopCat.{0}}

attribute [local instance] HasDerivedCategory.standard
variable (f : X ⟶ Y)

abbrev Complex (X : TopCat.{0}) := CochainComplex.Plus (Sh X)
abbrev Derived (X : TopCat.{0}) := DerivedCategory.Plus (Sh X)
abbrev Q (X : TopCat.{0}) : Complex X ⥤ Derived X := DerivedCategory.Plus.Q

abbrev raw : Complex X ⥤ Complex Y := (push f).mapCochainComplexPlus
abbrev R : Derived X ⥤ Derived Y := (push f).rightDerivedFunctorPlus
abbrev unit : raw f ⋙ Q Y ⟶ Q X ⋙ R f := (push f).rightDerivedFunctorPlusUnit

theorem q_iso {K L : Complex X} (φ : K ⟶ L) (h : CochainComplex.Plus.quasiIso _ φ) :
    IsIso ((Q X).map φ) := Localization.inverts (Q X) _ _ h

/-- A bounded below complex of flasque sheaves computes its own
derived direct image. The map is Mathlib's canonical unit. -/
theorem isIso_unit (K : Complex X) (h : Flasque K.obj) : IsIso ((unit f).app K) := by
  obtain ⟨n, hn⟩ := K.property
  have := hn
  obtain ⟨I, _, g, hg⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι (Sh X)).mapCochainComplexPlus.obj I
  have hj : Flasque J.obj := by
    intro i
    have : Injective (J.obj.X i) := (I.obj.X i).property
    exact injective_flasque _
  have : IsIso ((unit f).app J) := inferInstance
  have := q_iso g hg
  have := q_iso ((raw f).map g) (push_plus f g h hj hg)
  have w : (unit f).app K ≫ (R f).map ((Q X).map g) =
      (Q Y).map ((raw f).map g) ≫ (unit f).app J := ((unit f).naturality g).symm
  exact IsIso.of_isIso_fac_right w

def computes (K : Complex X) (h : Flasque K.obj) :
    (Q Y).obj ((raw f).obj K) ≅ (R f).obj ((Q X).obj K) := by
  have := isIso_unit f K h
  exact asIso ((unit f).app K)

end SharpPeriods.DerivedImage
