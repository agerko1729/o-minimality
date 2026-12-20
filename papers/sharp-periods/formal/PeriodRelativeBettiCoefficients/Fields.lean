module

public import PeriodRelativeBettiCoefficients.Evaluation
public import PeriodRelativeBettiCoefficients.Units

@[expose] public section

/-!
# The map induced on flat fields is their inclusion on every representative
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open Rational (ModC ModQ preExc preRes forget complexify commuteExc adjunction)

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)

local notation "T" => TopCat.of S

def inclusion : LocalSystem.localSystem F k ⟶ (Rational.forget T).obj (F.rule k).sheaf :=
  ⟨{ app W := Rational.linear (LocalSystem.sections F k W.unop).subtype.toAddMonoidHom
     naturality _ _ _ := rfl }⟩

def extendFields : (complexify T).obj (LocalSystem.localSystem F k) ⟶ (F.rule k).sheaf :=
  ((adjunction T).homEquiv _ _).symm (inclusion F k)

variable (h : Local.Stable F) (c : Contracts S)

theorem evaluate_field (U : Opens S) (v : cohom ℚ (F.tube U) k) :
    (Local.neighborhoodIso F k h c).hom.hom.app (op U)
        ((toSheafify (Family.J S) (F.localCohomology k)).app (op U)
        ((onCohomology F k).app (op U) (Rational.u _ v))) =
      (((LocalSystem.neighborhoodIso F k h c).hom.hom.app (op U)
        ((toSheafify (Family.J S) (LocalSystem.localCohomology k F)).app (op U) v)) :
          LocalSystem.sections F k U).val := by
  apply (F.rule k).ext
  intro x hx
  have he := LocalSystem.representative F k h c U x hx v
  have ht := Local.representative F k h c U x hx ((onCohomology F k).app (op U) (Rational.u _ v))
  refine ht.trans (Eq.trans ?_ he.symm)
  erw [identify_natural, Scalar.include_natural, evaluated]
  exact congrArg (pull k (F.insert hx)) (Rational.coef_eval (F.tube U) k v)

theorem on_fields :
    (commuteExc T).hom.app (LocalSystem.localCohomology k F) ≫
      (Image.sheafify T).map (onCohomology F k) ≫ (Local.neighborhoodIso F k h c).hom =
    (complexify T).map (LocalSystem.neighborhoodIso F k h c).hom ≫ extendFields F k := by
  apply ((adjunction T).homEquiv _ _).injective
  have eh := (adjunction T).homEquiv_naturality_left (LocalSystem.neighborhoodIso F k h c).hom (extendFields F k)
  have ee := ((adjunction T).homEquiv (LocalSystem.localSystem F k) (F.rule k).sheaf).apply_symm_apply (inclusion F k)
  refine Eq.trans ?_ ((eh.trans (congrArg ((LocalSystem.neighborhoodIso F k h c).hom ≫ ·) ee)).symm)
  apply adj_compare
  refine NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
  exact evaluate_field F k h c W.unop v

end SharpPeriods.RelativeBetti.Coefficients
