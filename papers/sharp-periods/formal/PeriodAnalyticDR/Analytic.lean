module

public import PeriodAnalyticDR.Terms
public import Mathlib.Analysis.Analytic.CPolynomial

@[expose] public section

/-!
# Analytic dependence of a pulled-back alternating form
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

open ContinuousAlternatingMap

variable {n m k : ℕ}

def coefficients (n k : ℕ) : Form n k →ₗ[ℂ] ((Fin k → Fin n) → ℂ) where
  toFun f v := f (fun i => Pi.basisFun ℂ _ (v i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficients_injective (n k : ℕ) : Function.Injective (coefficients n k) := by
  intro f g h
  have a : f.toAlternatingMap = g.toAlternatingMap :=
    (Pi.basisFun ℂ (Fin n)).ext_alternating (fun i _ => congrFun h i)
  ext v
  exact DFunLike.congr_fun a v

variable {y : Vec n}

theorem analytic_of_coefficients {f : Vec n → Form n k}
    (h : ∀ v, AnalyticAt ℂ (fun x => coefficients n k (f x) v) y) : AnalyticAt ℂ f y := by
  obtain ⟨g, hg⟩ := (coefficients n k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coefficients_injective _ _))
  have ha : AnalyticAt ℂ (fun x => coefficients n k (f x)) y := analyticAt_pi_iff.mpr h
  have e : g ∘ (fun x => coefficients n k (f x)) = f := funext fun z => DFunLike.congr_fun hg (f z)
  rw [← e]
  exact (g.toContinuousLinearMap.analyticAt _).comp ha

theorem analytic_comp {u : Vec n → Form m k} {v : Vec n → Vec n →L[ℂ] Vec m}
    (hu : AnalyticAt ℂ u y) (hv : AnalyticAt ℂ v y) :
    AnalyticAt ℂ (fun x => (u x).compContinuousLinearMap (v x)) y := by
  refine analytic_of_coefficients (fun a => ?_)
  have h : AnalyticAt ℂ (fun x => (u x).toContinuousMultilinearMap) y :=
    ((toContinuousMultilinearMapLI (𝕜 := ℂ) (E := Vec m) (F := ℂ) (ι := Fin k)).toContinuousLinearMap.analyticAt
      (𝕜 := ℂ) _).comp hu
  have h' : AnalyticAt ℂ (fun x i => v x (Pi.basisFun ℂ (Fin n) (a i))) y :=
    analyticAt_pi_iff.mpr fun i =>
      ((ContinuousLinearMap.apply ℂ (Vec m) (Pi.basisFun ℂ _ (a i))).analyticAt _).comp hv
  exact ContinuousMultilinearMap.analyticAt_apply.comp (h.prod h')

end SharpPeriods.AnalyticDR
