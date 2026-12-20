module

public import PeriodRelativeBettiCoefficients.Scheme
public import PeriodMixedComparison.Cohomology

@[expose] public section

/-!
# Rational germs of the derived image in the analytic solution space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite AlgebraicGeometry
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [Smooth S.hom] (P : GeometricPeriods.Pair S)
  (x : Schemes.Point S)

abbrev higher := Rational.higher P.p P.i P.degree
abbrev stalk := (higher P).presheaf.stalk x
abbrev spanQ := LocalSystem.values P.space P.degree x

def atFiber : stalk P x ≃ₗ[ℚ] spanQ P x :=
  LocalSystem.rationalStalk P.p P.i P.degree P.stable x

variable {x} {U : Opens (Schemes.Point S)} (hx : x ∈ U) (u : (higher P).presheaf.obj (op U))

theorem eval_germ : (atFiber P x ((higher P).presheaf.germ U x hx u)).val =
    (((LocalSystem.rational P.p P.i P.degree P.stable).hom.hom.app (op U) u :
      LocalSystem.sections P.space P.degree U).val.val x) := by
  let b := (LocalSystem.rational P.p P.i P.degree P.stable).hom.hom
  have he := TopCat.Presheaf.stalkFunctor_map_germ_apply (X := Image.space S) U x hx b u
  exact congrArg Subtype.val ((congrArg (LocalSystem.evaluate P.space P.degree x) he).trans
    (LocalSystem.read_germ P.space P.degree hx _))

theorem evaluate_germ : (atFiber P x ((higher P).presheaf.germ U x hx u)).val =
    ((Local.localSystem P.p P.i P.degree P.stable).hom.hom.app (op U)
      ((into P.p P.i P.degree).hom.app (op U) u) : (P.space.rule P.degree).sections U).val x := by
  rw [eval_germ]
  let A := (Rational.forget (Image.space S)).obj (P.space.rule P.degree).sheaf
  have h := NatTrans.congr_app (congrArg (fun f : higher P ⟶ A => f.hom)
    (on_rational P.p P.i P.degree P.stable)) (op U)
  exact congrArg (fun s : (P.space.rule P.degree).sections U => s.val x) (ConcreteCategory.congr_hom h u).symm

variable {P} (D : GeometricPeriods.Image P)

def toDR (x : Schemes.Point S) : stalk P x →ₗ[ℚ] HodgeComparison.Fibre D.M x :=
  ((D.identify.toDR x).toLinearMap.restrictScalars ℚ).comp
    ((spanQ P x).subtype.comp (atFiber P x).toLinearMap)

theorem injective (x : Schemes.Point S) : Function.Injective (toDR D x) :=
  (D.identify.toDR x).injective.comp (Subtype.val_injective.comp (atFiber P x).injective)

theorem agrees : toDR D x ((higher P).presheaf.germ U x hx u) =
    ((AnalyticDR.sheafIso D.F D.comparison).hom.hom.app (op U)
      ((into P.p P.i P.degree).hom.app (op U) u) : (HodgeSheaf.solutions D.F).sections U).val x :=
  (congrArg (D.identify.toDR x) (evaluate_germ P hx u)).trans
    (Local.agrees_on_sections P.p P.i P.degree P.stable D.F D.comparison _ hx)

end SharpPeriods.RelativeBetti.Coefficients
