module

public import Speissegger.Subanalytic.Compatible

/-!
# Expressions and finite sign conditions

The functions start with linear coordinates and constants. The
additional operations are total division, rational powers of
absolute values and analytic functions on closed cubes, extended
by zero. The metric on a finite tuple uses the maximum norm.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Terms

inductive Expression : (E → ℝ) → Prop
  | linear (L : E →L[ℝ] ℝ) : Expression L
  | const (a : ℝ) : Expression (fun _ => a)
  | add {f g} : Expression f → Expression g → Expression (f+g)
  | mul {f g} : Expression f → Expression g → Expression (f*g)
  | div {f g} : Expression f → Expression g → Expression (f/g)
  | power {f} (q : ℚ) : Expression f → Expression (fun x => |f x| ^ (q:ℝ))
  | box {ι : Type} [Fintype ι] {f : E → ι → ℝ} (h : ∀ i, Expression (fun x => f x i))
      {a : ι → ℝ} {r R : ℝ} (hr : 0 < r) (hR : r < R) {F : (ι → ℝ) → ℝ}
      (ha : AnalyticOnNhd ℝ F (Metric.closedBall a R)) :
      Expression ((Metric.closedBall a r).indicator F ∘ f)

inductive Basic : Set E → Prop
  | full : Basic univ
  | pos {f} : Expression f → Basic {x | 0 < f x}
  | zero {f} : Expression f → Basic {x | f x = 0}
  | inter {S T} : Basic S → Basic T → Basic (S ∩ T)

def Piecewise (f : E → ℝ) : Prop :=
  ∃ t : Finset (Set E), (∀ x, ∃ s ∈ t, x ∈ s) ∧
    ∀ s ∈ t, Basic s ∧ ∃ g, Expression g ∧ EqOn f g s

def QuantifierFree (S : Set E) : Prop :=
  ∃ t : Finset (Set E), S = (⋃ s ∈ t, s) ∧ ∀ s ∈ t, Basic s

end Terms
end Speissegger.Subanalytic
