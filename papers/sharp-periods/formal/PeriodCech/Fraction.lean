module

public import PeriodTriangulation.Syntax
public import PeriodCycles.Criterion

@[expose] public section

/-!
# Coordinates regular on a principal open set
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes Triangulating Size
open Volumes hiding Fits
open MvPolynomial (eval)

/-- A tuple of regular functions on a principal open set. -/
structure Fraction (n p : ℕ) where
  num : Fin p → RPoly n
  den : RPoly n

namespace Fraction

variable {n p d N j : ℕ} (R : Fraction n p)

def window := {x : RealSpace n | eval x R.den ≠ 0}

def value (x : RealSpace n) : RealSpace p := fun i => eval x (R.num i) / eval x R.den

theorem opened : IsOpen R.window := isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const

theorem continuous {x : RealSpace n} (hx : x ∈ R.window) : ContinuousAt R.value x :=
  continuousAt_pi.mpr (fun _ => (MvPolynomial.continuous_eval _).continuousAt.div
    (MvPolynomial.continuous_eval _).continuousAt hx)

structure Bounded (d : ℕ) : Prop where
  num : ∀ i, (R.num i).totalDegree ≤ d
  den : R.den.totalDegree ≤ d

theorem at_window (x : RealSpace n) (y : RealSpace p) :
    (x ∈ R.window ∧ R.value x = y) ↔ eval x R.den ≠ 0 ∧ ∀ i, eval x (R.num i) = eval x R.den * y i := by
  refine and_congr_right (fun hx => ?_)
  simp only [value,funext_iff,div_eq_iff hx,mul_comm]

theorem tests (h : R.Bounded d) (hd : Fits N j d) :
    Low N (j+3) (fun z : RealSpace (n+p) => initial z ∈ R.window ∧ R.value (initial z) = suffix z) := by
  let L := Copy.left n p
  let M := Copy.right n p
  have hd' : Fits N (j+1) (d+1) := (hd.add (Fits.one N)).widen (by omega)
  have den : Rep (fun x => eval x R.den) d := ⟨_,h.den,fun _ => rfl⟩
  have num i : Rep (fun x => eval x (R.num i)) d := ⟨_,h.num i,fun _ => rfl⟩
  have hz := (Low.eq (den.copy L) (Rep.const 0 d) hd).neg.widen (show j+1 ≤ j+2 by omega)
  have he := Low.eqs (fun i => ((num i).copy L).mono (show d ≤ d+1 by omega))
    (fun i => (den.copy L).mul (Rep.coordinate M i)) hd'
  exact (hz.both he).iff (fun z => (R.at_window _ _).symm)

end Fraction
end SharpPeriods.Cech
