module

public import PeriodRelativeBettiRational.Support
public import PeriodRelativeBettiScalar.Generator

@[expose] public section

/-!
# Projection to rational coefficients preserves relative constants
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Cycles.Transport Cycles.Chains Set

variable {X Y : TopCat.{0}} (Z : Set X) {U : Opens X} {n : ℕ}

theorem value_generator (a : Image.co Z U n) (σ : Simp U n) :
    Image.value Z a σ =
      a (Relative.generator (singularPair (Image.atOpen Z U)) ℂ n ((simplexEquiv U n).symm σ) 1) := by
  unfold Image.value Image.test rel
  simp only [LinearMap.comp_apply,encode_atom]
  rfl

theorem value_retract (a : Image.co Z U n) (σ : Simp U n) :
    Image.value Z (Scalar.onCo (Image.atOpen Z U) n Scalar.castQ
      (Scalar.onCo (Image.atOpen Z U) n Scalar.projectQ.toAddMonoidHom a)) σ =
      (Scalar.projectQ (Image.value Z a σ) : ℂ) := by
  erw [value_generator,Scalar.post_generator,Scalar.post_generator,value_generator]
  rfl

variable (i : Y ⟶ X)

theorem augment_retract :
    ret i ≫ src i ≫ (preRes X).map (Image.augment i) =
      (preRes X).map (Image.augment i) ≫ (projection (range i)).f 0 ≫ (inclusion (range i)).f 0 := by
  have h : ret i ≫ src i ≫ cI i = cI i ≫ exit X ≫ entry X := by
    rw [src_comm,← Category.assoc,ret_comm,Category.assoc]
  refine NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
  refine Image.value_ext (range i) fun σ => ?_
  change Image.value _ (Image.scal i W.unop 0 ((src i).app W ((ret i).app W a))) σ =
    Image.value _ (Scalar.onCo _ _ Scalar.castQ
      (Scalar.onCo _ _ Scalar.projectQ.toAddMonoidHom (Image.scal i W.unop 0 a))) σ
  erw [value_retract,Image.scal_value,Image.scal_value]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h W) a

abbrev once (X : TopCat.{0}) := HomologicalComplex.single (Psh X) sh 0
abbrev before := (once X).obj (support i)
abbrev beforeC := (HomologicalComplex.single (Image.Psh X) sh 0).obj (Image.supportPsh i)
abbrev afterC := (preResN X).obj (beforeC i)
abbrev identifyOnce : afterC i ≅ (once X).obj ((preRes X).obj (Image.supportPsh i)) :=
  (singleMapHomologicalComplex (preRes X) sh 0).app (Image.supportPsh i)

def leftIn : before i ⟶ afterC i := (once X).map (src i) ≫ (identifyOnce i).inv
def leftOut : afterC i ⟶ before i := (identifyOnce i).hom ≫ (once X).map (ret i)

theorem left_retract : leftIn i ≫ leftOut i = 𝟙 _ := by
  unfold leftIn leftOut
  erw [Category.assoc,Iso.inv_hom_id_assoc,← Functor.map_comp,src_ret,CategoryTheory.Functor.map_id]

abbrev startC := (preResN X).map (Image.start i)

theorem start_retract :
    leftOut i ≫ leftIn i ≫ startC i = startC i ≫ projection (range i) ≫ inclusion (range i) := by
  refine HomologicalComplex.Hom.ext (funext fun k => ?_)
  cases k with
  | succ k =>
    exact ((preRes X).map_isZero (isZero_single_obj_X sh 0 (Image.supportPsh i) (k+1) (by omega))).eq_of_src _ _
  | zero =>
    have h : (startC i).f 0 = (preRes X).map (Image.augment i) :=
      congrArg (preRes X).map (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (Image.augment i) (Image.augment_d i))
    change _ ≫ _ ≫ (startC i).f 0 = (startC i).f 0 ≫ _ ≫ _
    rw [h]
    exact augment_retract i

end SharpPeriods.RelativeBetti.Rational
