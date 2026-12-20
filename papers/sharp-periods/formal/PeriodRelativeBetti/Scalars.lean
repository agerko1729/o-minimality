module

public import PeriodCycles.Homology
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# Extension of scalars from integral to complex chains and homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators


open CategoryTheory CategoryTheory.Limits Cycles.Transport

abbrev Z := ModuleCat.of ℤ ℤ
abbrev C := ModuleCat.of ℂ ℂ
abbrev extend : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℂ := ModuleCat.extendScalars (algebraMap ℤ ℂ)

instance : PreservesFiniteLimits extend :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)

instance : extend.Additive := extend.additive_of_preserves_binary_products

abbrev chains := extend.mapHomologicalComplex (.down ℕ)

def baseIso {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R R) ≅ ModuleCat.of S S := by
  let : Algebra R S := f.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso

def scalar : extend.obj Z ≅ C := baseIso _

def absolute : (SSet.chainComplexFunctor _).obj Z ⋙ chains ≅ (SSet.chainComplexFunctor _).obj C :=
  SSet.chainComplexFunctorObjCompMapIso extend Z ≪≫ (SSet.chainComplexFunctor _).mapIso scalar

def commutes (n : ℕ) :
    chains ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℂ) (.down ℕ) n ≅
      HomologicalComplex.homologyFunctor (ModuleCat ℤ) (.down ℕ) n ⋙ extend :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso extend) (by
    intro K L f
    exact ShortComplex.mapHomologyIso_hom_naturality ((HomologicalComplex.shortComplexFunctor _ _ n).map f) extend)

def integral (n : ℕ) : TopPair.{0} ⥤ ModuleCat.{0} ℤ := singularPairs ⋙ SSetPair.homologyFunctor Z n

end SharpPeriods.RelativeBetti
