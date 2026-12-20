module

public import PeriodRelativeBettiRational.Restrict
public import PeriodRelativeBettiRational.Extend
public import PeriodRelativeBettiRational.Opens

@[expose] public section

/-!
# Complexification of the derived category of rational sheaves
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

variable (X : TopCat.{0})

instance : (preExc X).Additive := (preExc X).additive_of_preserves_binary_products
instance : (complexify X).Additive := (complexify X).additive_of_preserves_binary_products

def commuteExc : sheaf X ⋙ complexify X ≅ preExc X ⋙ Image.sheafify X :=
  ((sheafificationAdjunction (J X) ModQ).comp (adjunction X)).leftAdjointUniq
    ((scalarAdj.whiskerRight (Opens X)ᵒᵖ).comp (sheafificationAdjunction (J X) ModC))

abbrev preExcN := (preExc X).mapHomologicalComplex sh
abbrev complexN := (complexify X).mapHomologicalComplex sh

def commuteExcN (L : CochainComplex (Psh X) ℕ) :
    (complexN X).obj ((sheafN X).obj L) ≅
      ((Image.sheafify X).mapHomologicalComplex sh).obj ((preExcN X).obj L) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (commuteExc X).app (L.X n))
    (fun _ _ _ => ((commuteExc X).hom.naturality _).symm)

abbrev change : Complex X ⥤ DerivedImage.Derived X := (complexify X).mapCochainComplexPlus ⋙ DerivedImage.Q X

theorem change_inverts : (CochainComplex.Plus.quasiIso (Sh X)).IsInvertedBy (change X) := by
  intro K L g hg
  apply Localization.inverts (DerivedImage.Q X) (CochainComplex.Plus.quasiIso _) _
  apply (CochainComplex.Plus.quasiIso_iff _ _).mpr
  exact exact_quasi (complexify X) g.hom ((CochainComplex.Plus.quasiIso_iff _ _).mp hg)

/-- The functor induced by exact sheafification of scalar extension. -/
def scalarExtension : Derived X ⥤ DerivedImage.Derived X :=
  Localization.lift (change X) (change_inverts X) (Q X)

def scalarExtensionIso : Q X ⋙ scalarExtension X ≅ change X :=
  Localization.fac (change X) (change_inverts X) (Q X)

def scalarPositive (K : CochainComplex (Sh X) ℕ) :
    (scalarExtension X).obj ((Q X).obj (positive K)) ≅
      (DerivedImage.Q X).obj (DerivedImage.positive ((complexN X).obj K)) :=
  (scalarExtensionIso X).app (positive K) ≪≫ (DerivedImage.Q X).mapIso (plusIso (complexify X) K)

end SharpPeriods.RelativeBetti.Rational
