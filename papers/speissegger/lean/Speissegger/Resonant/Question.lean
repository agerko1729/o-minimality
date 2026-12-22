module

public import Speissegger.QuestionAdapted
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A resonant saddle with nonconstant Dulac coefficients

The analytic polynomial field is specified in ambient coordinates.
The first transition runs from the top to the right of the open square.
Its continuation has an expansion with coefficient polynomials of
every natural degree.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Resonant
open Question
set_option autoImplicit false


def field (s : Space) : Space :=
  let p := s.1.1
  let q := s.1.2
  let d := 1 - s.2
  let A := d^2*p
  let B := -q*(d^2+p*q)
  let h := p*A + q*B
  ((d*A-p*h, d*B-q*h), d*h)

def gain (z : Plane) := (1-(liftPoint z).2)^3
def transit (r : ℝ) := r/(1-r*Real.log r)
def continuation (z : ℂ) := Complex.exp (-z) / (1+z*Complex.exp (-z))

def entry (r : ℝ) := liftPoint (r,1)
def exit (r : ℝ) := liftPoint (1,r)
def unit : Set ℝ := Ioo 0 1
def sides : Set Plane := unit ×ˢ {1} ∪ {1} ×ˢ unit
def square : Set Plane := unit ×ˢ unit

def Saddle : Prop :=
  AnalyticField field ∧
  (∀ z, 0 < gain z ∧ planeField field z = gain z • (z.1,-z.2*(1+z.1*z.2))) ∧
  Adapted field sides {square} ∧
  (∀ r ∈ unit, transit r ∈ unit ∧
    next field (gates sides false) (interiors {square}) (entry r) (exit (transit r)) ∧
    nextOriented field (gates sides false) (interiors {square}) (entry r) (exit (transit r))) ∧
  Correspondence transit ∧
  (∃ (C : ℝ) (s : DulacSeries), Expansion transit C continuation s ∧
    ∀ j : ℕ, s.exponent j = (j:ℝ)+1 ∧ s.polynomial j = (-Polynomial.X)^j ∧
      (s.polynomial j).natDegree = j) ∧
  (¬∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g =ᶠ[𝓝[>] 0] transit) ∧
  AlmostRegular transit

end Speissegger.Resonant
