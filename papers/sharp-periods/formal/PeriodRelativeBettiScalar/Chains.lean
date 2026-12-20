module

public import PeriodRelativeBetti.Coefficient

@[expose] public section

/-!
# Change from integral chains to any field of characteristic zero
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Cycles.Transport

variable (K : Type) [Field K] [CharZero K]

abbrev unit := ModuleCat.of K K
abbrev extend : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} K := ModuleCat.extendScalars (algebraMap ℤ K)
abbrev restrict : ModuleCat.{0} K ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars (algebraMap ℤ K)
abbrev adj : extend K ⊣ restrict K := ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ K)

instance : PreservesFiniteLimits (extend K) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)

instance : (extend K).Additive := (extend K).additive_of_preserves_binary_products

abbrev chains := (extend K).mapHomologicalComplex (.down ℕ)

def absolute : (SSet.chainComplexFunctor _).obj Z ⋙ chains K ≅ (SSet.chainComplexFunctor _).obj (unit K) :=
  SSet.chainComplexFunctorObjCompMapIso (extend K) Z ≪≫ (SSet.chainComplexFunctor _).mapIso (baseIso _)

def commutes (n : ℕ) :
    chains K ⋙ HomologicalComplex.homologyFunctor (ModuleCat K) (.down ℕ) n ≅
      HomologicalComplex.homologyFunctor (ModuleCat ℤ) (.down ℕ) n ⋙ extend K :=
  NatIso.ofComponents (fun T => (T.sc n).mapHomologyIso (extend K)) (by
    intro T U f
    exact ShortComplex.mapHomologyIso_hom_naturality ((HomologicalComplex.shortComplexFunctor _ _ n).map f) (extend K))

variable (P : SSetPair.{0})

theorem relative_ext :
    ∃ i : (chains K).obj (P.chainComplex Z) ≅ P.chainComplex (unit K),
      (chains K).map (P.chainComplexπ Z) ≫ i.hom = (absolute K).hom.app P.right ≫ P.chainComplexπ (unit K) :=
  quotient_iso (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex Z) (chains K))
    (P.isColimitCokernelCoforkChainComplex (unit K)) ((absolute K).app P.left) ((absolute K).app P.right)
    ((absolute K).hom.naturality P.hom)

def relative (P : SSetPair.{0}) := (relative_ext K P).choose

theorem project : (chains K).map (P.chainComplexπ Z) ≫ (relative K P).hom = (absolute K).hom.app P.right ≫ P.chainComplexπ (unit K) :=
  (relative_ext K P).choose_spec

theorem natural {P Q : SSetPair.{0}} (f : P ⟶ Q) :
    (chains K).map (SSetPair.chainComplexMap f Z) ≫ (relative K Q).hom =
      (relative K P).hom ≫ SSetPair.chainComplexMap f (unit K) := by
  have he : Epi ((chains K).map (P.chainComplexπ Z)) := Cofork.IsColimit.epi
    (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex Z) (chains K))
  have h : (chains K).map (SSet.chainComplexMap f.hom.right Z) ≫ (absolute K).hom.app Q.right =
      (absolute K).hom.app P.right ≫ SSet.chainComplexMap f.hom.right (unit K) := (absolute K).hom.naturality f.hom.right
  rw [← cancel_epi ((chains K).map (P.chainComplexπ Z)),← Category.assoc,← Functor.map_comp,
    ← proj_natural,Functor.map_comp,Category.assoc,project,← Category.assoc,h,Category.assoc,proj_natural,
    ← Category.assoc,← project,Category.assoc]

def relativeIso : (SSetPair.chainComplexFunctor _).obj Z ⋙ (chains K) ≅ (SSetPair.chainComplexFunctor _).obj (unit K) :=
  NatIso.ofComponents (relative K) (fun f => natural K f)

end SharpPeriods.RelativeBetti.Scalar
