module

public import PeriodRelativeBetti.Functorial

@[expose] public section

/-!
# The homology base-change isomorphism on cycle representatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits RelativeBetti.Kronecker

variable {R T : Type} [CommRing R] [CommRing T] (F : ModuleCat.{0} R ⥤ ModuleCat.{0} T)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (u : ∀ A : ModuleCat.{0} R, A → F.obj A)
  (hu : ∀ {A B : ModuleCat.{0} R} (f : A ⟶ B) (x : A), u B (f x) = F.map f (u A x))
  (S : Short R)

include hu in
theorem map_cls (x : Closed S) (y : Closed (S.map F)) (h : u _ x.val = y.val) :
    (S.mapHomologyIso F).inv (u _ (cls S x)) = cls (S.map F) y := by
  let U := S.map F
  let a := S.moduleCatCyclesIso.inv x
  let b := U.moduleCatCyclesIso.inv y
  have ha : S.iCycles a = x.val := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles x
  have hb : U.iCycles b = y.val := ConcreteCategory.congr_hom U.moduleCatCyclesIso_inv_iCycles y
  let D := S.homologyData.left
  let c := F.map D.cyclesIso.hom ≫ (D.map F).cyclesIso.inv
  have he : c ≫ U.iCycles = F.map S.iCycles := by
    erw [show c = _ ≫ _ from rfl,Category.assoc,(D.map F).cyclesIso_inv_comp_iCycles]
    change _ ≫ F.map D.i = _
    rw [← F.map_comp,D.cyclesIso_hom_comp_i]
  have eq : c (u _ a) = b := by
    apply (ModuleCat.mono_iff_injective U.iCycles).mp inferInstance
    exact (ConcreteCategory.congr_hom he _).trans ((hu _ a).symm.trans
      ((congrArg (u _) ha).trans (h.trans hb.symm)))
  have hd : S.homologyπ = D.cyclesIso.hom ≫ D.π := by
    rw [← D.homologyπ_comp_homologyIso_hom]
    change S.homologyπ = S.homologyπ ≫ S.leftHomologyIso.inv ≫ S.leftHomologyIso.hom
    simp
  have hp : F.map S.homologyπ ≫ (S.mapHomologyIso F).inv = c ≫ U.homologyπ := by
    erw [hd,F.map_comp,Category.assoc]
    change _ ≫ (D.map F).π ≫ (D.map F).homologyIso.inv = _
    erw [(D.map F).π_comp_homologyIso_inv,← Category.assoc]
  rw [cls_eq,cls_eq,hu]
  exact (ConcreteCategory.congr_hom hp _).trans (congrArg U.homologyπ eq)

end SharpPeriods.RelativeBetti.Scalar
