module

public import PeriodTransverseBetti.Image

@[expose] public section

/-!
# Local frames of the geometric higher direct image
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Finite rank charts of the actual analytic horizontal sheaf
-/

section n0framegeo

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology AlgebraicGeometry Schemes
open AlgebraicGeometry HodgeComparison HodgeSheaf
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
 [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
variable (D : AlgebraicBundle.Local F)
abbrev region : Opens (Points X) := ⟨D.O,D.opened⟩

def column (v : Module.Dual ℂ (Space D.r)) : (HodgeSheaf.solutions F).sections (region F D) :=
  ⟨Rule.cut (region F D) (constantSection D v),(HodgeSheaf.solutions F).cut_mem _ fun _ hx => constant_mem D hx v⟩

theorem column_eq (x : region F D) (v : Module.Dual ℂ (Space D.r)) :
    (column F D v).val x.val = (D.basis x.val x.2).symm.dualMap v := by
  change Rule.cut (region F D) (constantSection D v) x.val = _
  rw [Rule.cut_eq _ x.2,constantSection,dite_eq_left (show x.val∈D.O from x.2)]
  rfl

def columns : Module.Dual ℂ (Space D.r) →ₗ[ℂ] (HodgeSheaf.solutions F).sections (region F D) where
  toFun := column F D
  map_add' v w := by
    refine (HodgeSheaf.solutions F).ext fun x hx => ?_
    exact (column_eq F D ⟨x,hx⟩ _).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (column_eq F D ⟨x,hx⟩ _).symm (column_eq F D ⟨x,hx⟩ _).symm))
  map_smul' a w := by
    refine (HodgeSheaf.solutions F).ext fun x hx => ?_
    exact (column_eq F D ⟨x,hx⟩ _).trans ((map_smul _ _ _).trans
      (congrArg (a • ·) (column_eq F D ⟨x,hx⟩ _).symm))

def frame : Window (region F D) (HodgeSheaf.solutions F).sheaf := by
  let e := (Pi.basisFun ℂ (Fin D.r)).dualBasis.equivFun.symm
  refine ⟨D.r, ModuleCat.ofHom ((columns F D).comp e.toLinearMap),fun x => ?_⟩
  let S := HodgeSheaf.solutions_system F
  let b := (e.trans (D.basis x.val x.prop).symm.dualMap).trans (S.fiber x.val).symm
  have h (v) : (HodgeSheaf.solutions F).germ x.prop (column F D (e v)) = b v := by
    apply (S.fiber _).injective
    rw [S.at_germ,column_eq F D x]
    unfold b
    rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    rfl
  exact (funext h).symm ▸ b.bijective

theorem frames (x : Points X) : Frames (HodgeSheaf.solutions F).sheaf x := by
  obtain ⟨D,hx,_⟩ := AlgebraicBundle.solutions F x Filter.univ_mem
  exact ⟨region F D,hx,⟨frame F D⟩⟩

end n0framegeo

/-!
## Local frames of the geometric higher direct image
-/

section n0frames

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
open scoped Topology
open RelativeBetti
variable {U : Opens X} {A B : Sh X}
def Window.transport (w : Window U A) (a : A ≅ B) : Window U B where
  rank := w.rank
  sections := w.sections ≫ (global U).map a.hom
  germs x := by
    have he (v) : B.presheaf.germ U x.val x.2 ((w.sections ≫ (global U).map a.hom) v) =
        (stalk x.val).map a.hom (A.presheaf.germ U x.val x.2 (w.sections v)) :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U _ _ a.hom.hom _).symm
    refine (funext he).symm ▸ ?_
    exact ((ConcreteCategory.isIso_iff_bijective _).mp ((stalk x.val).mapIso a).isIso_hom).comp (w.germs x)
theorem Frames.move (a : A ≅ B) (x : X) (ha : Frames A x) : Frames B x := by
  obtain ⟨U,hx,⟨w⟩⟩ := ha
  exact ⟨U,hx,⟨w.transport a⟩⟩

open AlgebraicGeometry GeometricPeriods
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
theorem betti_frames (x : Schemes.Point S) : Frames P.cohom x := by
  let D := GeometricGlobal.image P 0
  exact (frames D.F x).move (AnalyticDR.sheafIso D.F D.comparison).symm x

end n0frames

end
end SharpPeriods.TransverseBetti
