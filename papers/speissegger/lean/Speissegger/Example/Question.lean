module

public import Speissegger.QuestionAdapted

/-!
# A flat saddle-node correspondence

This statement imports only the mathematical statement modules and Mathlib.
The field is polynomial in the three ambient coordinates. The regular
branch crosses the ordinary open unit square from top to right.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Example
open Question
set_option autoImplicit false


def node (s : Space) : Space :=
  let p := s.1.1
  let q := s.1.2
  let d := 1 - s.2
  let A := p^2
  let B := -d*q
  let h := p*A + q*B
  ((d*A-p*h, d*B-q*h), d*h)

def gain (z : Plane) := (1-(liftPoint z).2)^2
def transit (t : ℝ) := if t ≤ 0 then 0 else Real.exp (1-1/t)
def entry (t : ℝ) := liftPoint (t,1)
def exit (t : ℝ) := liftPoint (1,t)
def unit : Set ℝ := Ioo 0 1
def sides : Set Plane := unit ×ˢ {1} ∪ {1} ×ˢ unit
def square : Set Plane := unit ×ˢ unit

def SaddleNode : Prop :=
  AnalyticField node ∧
  (∀ z, 0 < gain z ∧ planeField node z = gain z • (z.1^2,-z.2)) ∧
  Adapted node sides {square} ∧
  (∀ t ∈ unit, transit t ∈ unit ∧
    next node (gates sides false) (interiors {square}) (entry t) (exit (transit t)) ∧
    nextOriented node (gates sides false) (interiors {square}) (entry t) (exit (transit t))) ∧
  Correspondence transit ∧
  (∀ n : ℕ, Tendsto (fun t => transit t / t^n) (𝓝[>] 0) (𝓝 0)) ∧
  ¬∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g =ᶠ[𝓝[>] 0] transit

end Speissegger.Example
