module

public import Speissegger.LimitQuestion
public import Speissegger.CycleQuestion

/-! # Ordered limits for the complete polynomial family on the Poincaré sphere -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.LimitQuestion
open Question

set_option autoImplicit false

/-- The full orbits may be marked at an arbitrary point. No convergence
is required of their coefficients or of the chosen marks. -/
def PolynomialLimits (L : FirstOrder.Language) [L.Structure ℝ] :=
  ∀ k, CircuitLimits L (CycleQuestion.compactified k) univ ∧
    ∃ K > (0:ℝ), ∀ (a : ℕ → CycleQuestion.Data k) (C : ℕ → Set Space) (x : ℕ → Space),
    (∀ j, CycleQuestion.Orbit sphere (fun z => CycleQuestion.compactified k (a j,z)) (C j)) →
    (∀ j, x j ∈ C j) → ∃ (γ : ℕ → Path) (T : ℕ → ℝ),
      (∀ j, OnCircuit (CycleQuestion.compactified k) univ (a j) (γ j) 0 (T j) ∧
        γ j 0 = x j ∧ γ j (T j) = x j ∧ γ j '' Icc 0 (T j) = C j) ∧
      OrderedLimit L K γ (fun _ => 0) T

end Speissegger.LimitQuestion
