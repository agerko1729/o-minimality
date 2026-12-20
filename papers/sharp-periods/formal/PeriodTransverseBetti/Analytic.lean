module

public import PeriodTransverseBetti.Fibers
public import PeriodTransverseBetti.Shifts

@[expose] public section

/-!
# Nearby cycles of the analytic de Rham complex at a regular value
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## The constant jet comparison on the actual stalk of a flat bundle
-/

section n0jet

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology AlgebraicGeometry Schemes
open AlgebraicGeometry HodgeComparison HodgeSheaf
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
 [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
open TransverseSpecialization SpecializationRelative SpecializationPiece
attribute [local instance] HasDerivedCategory.standard
variable (V : Op X) (g : Op.ring V) (A : KM (F.affine V) g) (h : A.V 1 = ⊤)
  (x : zeroSet V g)
abbrev localSystem := (HodgeSheaf.solutions F).sheaf
abbrev onZero := (back (center V g)).obj (localSystem F)
def original : (stalk x).obj (onZero F V g) ≅ ModuleCat.of ℂ (Module.Dual ℂ (Dual M x.val)) :=
  (fiber (center V g) x (localSystem F)).symm ≪≫ ((HodgeSheaf.solutions_system F).fiber x.val).toModuleIso

def JetPairing :=
  ∃! e : Dual M x.val ≃ₗ[ℂ] Test F V g A x,
    (∀t v,e t (sectionMap A h v) = t.eval v) ∧
      ∃! a : (stalk x).obj (onZero F V g) ≅ ModuleCat.of ℂ (Module.Dual ℂ (Test F V g A x)),
        a ≪≫ e.dualMap.toModuleIso = original F V g x

theorem jetPairing : JetPairing F V g A h x := by
  let e := LinearEquiv.ofBijective (evaluate F V g A h x) (evaluate_bijective F V g A h x)
  let u := e.dualMap.toModuleIso
  let b := original F V g x
  have h' : (b ≪≫ u.symm) ≪≫ u = b := Iso.ext (by
    change (b.hom ≫ u.inv) ≫ u.hom = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id])
  refine ⟨e,⟨read_eval F V g A h x,b ≪≫ u.symm,h',
    fun _ he => Iso.ext ((cancel_mono u.hom).mp (congrArg Iso.hom (he.trans h'.symm)))⟩,
    fun _ k => LinearEquiv.ext fun t => LinearMap.ext fun w => ?_⟩
  obtain ⟨v,rfl⟩ := onto A h w
  exact (k.1 t v).trans (read_eval F V g A h x t v).symm

def Algebraic :=
  ∃h : A.V 1 = ⊤, N A 1 = 0 ∧ (∀a : ℚ,a<1 → Subsingleton (Piece A a)) ∧
    Restricts (M:=Op.sections V M) (L:=supported A) (sectionMap A h) g ∧ ∀x,JetPairing F V g A h x

theorem algebraic (t : SimpleZeros V g) : Algebraic F V g A := by
  have _ := SpecializationSheaf.finite M V
  have _ := SpecializationSheaf.projective M V
  have h := TransverseSpecialization.top A ((simple_iff V g).mp t)
  exact ⟨h,no_residue A h,fun _ => early_vanish A h,⟨onto A h,kernel A h⟩,jetPairing F V g A h⟩

end n0jet

/-!
## Nearby cycles of the analytic de Rham complex at a regular value
-/

section n0analytic

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology AlgebraicGeometry Schemes
open AlgebraicGeometry HodgeComparison HodgeSheaf
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
 [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
open TransverseSpecialization SpecializationRelative SpecializationPiece
attribute [local instance] HasDerivedCategory.standard
variable (V : Op X) (g : Op.ring V) (A : KM (F.affine V) g) (h : A.V 1 = ⊤)
  (x : zeroSet V g)
def poincare : (TransverseBetti.placed (Points X)).obj (localSystem F) ≅
    DerivedCategory.Q.obj (AnalyticDR.complex F) :=
  (DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫ AnalyticDR.unshift F (AnalyticDR.realize F 0 (Iso.refl _))

def placedBack {Y Z : TopCat.{0}} (i : Z ⟶ Y) (B : Sh Y) :
    (back i).mapDerivedCategory.obj ((TransverseBetti.placed Y).obj B) ≅
    (TransverseBetti.placed Z).obj ((back i).obj B) :=
  (back i).mapDerivedCategory.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app B) ≪≫
    (back i).mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex (back i) (.up ℤ) 0).app B) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm

variable (d : ℤ)
abbrev analyticComplex := (shiftFunctor (derived (Points X)) d).obj (DerivedCategory.Q.obj (AnalyticDR.complex F))
def analyticLift : DerivedCategory.Plus.ι.obj ((shifted (Points X) d).obj (localSystem F)) ≅ analyticComplex F d :=
  ((DerivedCategory.Plus.ι.commShiftIso d).app ((singleD _).obj (localSystem F))) ≪≫
    (shiftFunctor _ d).mapIso (poincare F)
def analyticPlus : DerivedImage.Derived (Points X) :=
  ⟨analyticComplex F d,DerivedCategory.TStructure.t.plus.prop_of_iso
    (analyticLift F d) ((shifted (Points X) d).obj (localSystem F)).property⟩
def analyticSource : (shifted (Points X) d).obj (localSystem F) ≅ analyticPlus F d :=
  ObjectProperty.isoMk _ (analyticLift F d)
def analyticPull : (shiftFunctor (derived (zeroSet V g)) (d-1)).obj
    ((TransverseBetti.placed (zeroSet V g)).obj (onZero F V g)) ≅
    (back (center V g)).mapDerivedCategory.obj (analyticComplex F (d-1)) :=
  let i := center V g
  let q := (back i).mapDerivedCategory
  (shiftFunctor _ (d-1)).mapIso ((placedBack i _).symm ≪≫ q.mapIso (poincare F)) ≪≫
    ((q.commShiftIso (d-1)).app _).symm

abbrev NormalDR := (normalize (Y:=Points X) (Op.value V g) (center V g)).obj (analyticPlus F d) ≅
    (back (center V g)).mapDerivedCategory.obj (analyticComplex F (d-1))

def CompatibleDR (t : SimpleZeros V g) (e : NormalDR F V g d) :=
  (normalize (Y:=Points X) (Op.value V g) (center V g)).mapIso (analyticSource F d) ≪≫ e =
    perverse (Y:=Points X) (Op.value V g) (center V g) (localSystem F) d (normal_zero V g M t)
      (fun x => frames F x.val) ≪≫ analyticPull F V g d

def SmoothDR (t : SimpleZeros V g) :=
  SmoothNearby (Y:=Points X) (Op.value V g) (center V g) (localSystem F) ∧
    ∀d : ℤ,∃! e,CompatibleDR F V g d t e

theorem smooth_dr (t : SimpleZeros V g) : SmoothDR F V g t := by
  refine ⟨smooth _ _ _ (normal_zero V g M t) (fun x => frames F x.val),fun d => ?_⟩
  unfold CompatibleDR
  let a := (normalize (Y:=Points X) (Op.value V g) (center V g)).mapIso (analyticSource F d)
  let b := perverse (Y:=Points X) (Op.value V g) (center V g) (localSystem F) d (normal_zero V g M t)
    (fun x => frames F x.val) ≪≫ analyticPull F V g d
  have h : a ≪≫ (a.symm ≪≫ b) = b := Iso.ext (a.hom_inv_id_assoc b.hom)
  exact ⟨_,h,fun _ h' => Iso.ext ((cancel_epi a.hom).mp (congrArg Iso.hom (h'.trans h.symm)))⟩

end n0analytic

end
end SharpPeriods.TransverseBetti
