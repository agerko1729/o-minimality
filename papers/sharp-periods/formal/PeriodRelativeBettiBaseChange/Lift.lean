module

public import PeriodRelativeBettiRational.Complexify
public import PeriodRelativeBettiExact.Derived

@[expose] public section

/-!
# Exact functors on bounded below derived categories and their nonnegative models
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open LongExact.Snake

namespace Lift
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

abbrev functor := F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q

omit [HasDerivedCategory C] in
theorem inverts : (CochainComplex.Plus.quasiIso C).IsInvertedBy (functor F) := by
  intro K L g hg
  apply Localization.inverts (DerivedCategory.Plus.Q (C := D)) (CochainComplex.Plus.quasiIso D) _
  apply (CochainComplex.Plus.quasiIso_iff _ _).mpr
  exact Rational.exact_quasi F g.hom ((CochainComplex.Plus.quasiIso_iff _ _).mp hg)

def through : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  Localization.lift (functor F) (inverts F) DerivedCategory.Plus.Q

def factors : DerivedCategory.Plus.Q ⋙ through F ≅ functor F :=
  Localization.fac (functor F) (inverts F) DerivedCategory.Plus.Q

abbrev send (K : CochainComplex C ℕ) := DerivedCategory.Plus.Q.obj (Rational.positive K)
def map {K L : CochainComplex C ℕ} (a : K ⟶ L) : send K ⟶ send L :=
  DerivedCategory.Plus.Q.map (Rational.extendMap K a)

def positive (K : CochainComplex C ℕ) : (through F).obj (send K) ≅ send ((lifted F).obj K) :=
  (factors F).app (Rational.positive K) ≪≫ DerivedCategory.Plus.Q.mapIso (Rational.plusIso F K)

abbrev degree (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C] (k : ℕ) :=
  DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor C k

def units (K : CochainComplex C ℕ) (n : ℕ) : (degree C n).obj (send K) ≅ K.homology n :=
  (DerivedCategory.homologyFunctor C n).mapIso ((DerivedCategory.Plus.QCompιIso C).app (Rational.positive K)) ≪≫
    degrees (K.extend embeddingUpNat) n ≪≫ hv K n

theorem natural {K L : CochainComplex C ℕ} (a : K ⟶ L) (n : ℕ) :
    (degree C n).map (map a) ≫ (units L n).hom = (units K n).hom ≫ homologyMap a n := by
  have he := (DerivedCategory.homologyFunctor C n).congr_map
    ((DerivedCategory.Plus.QCompιIso C).hom.naturality (Rational.extendMap K a))
  rw [Functor.map_comp,Functor.map_comp] at he
  exact LongExact.Trio.Model.two_squares he (LongExact.Trio.Model.two_squares
    ((DerivedCategory.homologyFunctorFactors C n).hom.naturality (HomologicalComplex.extendMap a embeddingUpNat))
    (extendHomologyIso_hom_naturality a embeddingUpNat rfl))

end Lift

end SharpPeriods.RelativeBetti.BaseChange
