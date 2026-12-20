module

public import PeriodCurveAlgebraicity.Functions

@[expose] public section

/-!
# Transcendence degree of the algebraic closure of a single parameter
-/

noncomputable section

namespace SharpPeriods.CurveAlgebraicity

open Set Function Filter
open SharpLN.LN AlgebraicBundleSheet Cycles Cycles.Chains Volumes Boxes Charts
open scoped BigOperators Classical Topology
set_option autoImplicit false

variable {B:Type} [CommRing B] [Algebra ℂ B] [IsDomain B]
def line (t:B) := Algebra.adjoin ℂ (range ![t])
abbrev roots (t:B) := Subalgebra.algebraicClosure (line t) B
abbrev values (t:B) := (roots t).restrictScalars ℂ

theorem size (t : B) : Algebra.trdeg ℂ (values t)≤1 := by
  have w : line t=(Polynomial.aeval (R:=ℂ) t).range := by
    unfold line
    rw [show range ![t]={t} from Set.range_unique,Algebra.adjoin_singleton_eq_range_aeval]
  have h : Algebra.trdeg ℂ (line t)≤1 := by
    rw [w]
    let f := Polynomial.aeval (R:=ℂ) t
    have a := trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    rw [←(IsTranscendenceBasis.polynomial Unit ℂ).cardinalMk_eq_trdeg] at a
    simpa using a
  change Algebra.trdeg ℂ (roots t)≤1
  have : FaithfulSMul (line t) (roots t) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun _ _ e => Subtype.ext (congrArg (fun z:roots t => (z:B)) e))
  rw [←trdeg_add_eq ℂ (line t),trdeg_eq_zero (R:=line t) (A:=roots t),add_zero]
  exact h

theorem over_line (t y:B) (h:Transcendental ℂ t) (b:¬AlgebraicIndependent ℂ ![t,y]) :
    y∈values t := by
  change IsAlgebraic (line t) y
  by_contra s
  have u := ((algebraicIndependent_iff_transcendental.mpr h).option_iff_transcendental y).mpr s
  let g : Fin 2 → Option (Fin 1) := ![some 0,none]
  have i : Injective g := by decide
  have e : (fun o:Option (Fin 1) => o.elim y ![t]) ∘ g=![t,y] := by
    funext j;fin_cases j <;> rfl
  exact b (e ▸ u.comp g i)


end SharpPeriods.CurveAlgebraicity
