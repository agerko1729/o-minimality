import SharpPeriods.Legendre
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Set.Card

/-!
# The real Legendre oval, Theorem 2.4

Only the degree bounds are input. In particular a zero test, a zero
weight, constant parameters and tests vanishing on intervals are allowed.
The argument of the complete elliptic integral is the parameter.
-/

namespace LegendreBound

open Set

/-- The parameter set tested in §2.4. The ordinate is the weighted period. -/
def test (p q : Polynomial ℝ) (P : MvPolynomial (Fin 2) ℝ) : Set ℝ :=
  {x | p.eval x ∈ Ioo 0 1 ∧
    MvPolynomial.eval ![x, q.eval x * (4 * SharpPeriods.Legendre.K (p.eval x))] P = 0}

/-- Distinct nonempty connected components, as subsets of the real line. -/
def components (s : Set ℝ) : Set (Set ℝ) := connectedComponentIn s '' s

/-- The global upper bound for positive degree budgets. -/
def UpperBound : Prop :=
  ∀ (d r : ℕ), 1 ≤ d → 1 ≤ r →
    ∀ (p q : Polynomial ℝ) (P : MvPolynomial (Fin 2) ℝ),
      p.natDegree ≤ d → q.natDegree ≤ d → P.totalDegree ≤ r →
      (components (test p q P)).Finite ∧
        (components (test p q P)).ncard ≤ 6*r^2 + (9*d-8)*r + 2*d-1

/-- The upper bound for constant tests. -/
def ConstantBound : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (p q : Polynomial ℝ) (P : MvPolynomial (Fin 2) ℝ),
    p.natDegree ≤ d → P.totalDegree = 0 →
    (components (test p q P)).Finite ∧ (components (test p q P)).ncard ≤ d

/-- The numerical example, for all real polynomial inputs in the stated budgets. -/
def Example107 : Prop :=
  ∀ (p q : Polynomial ℝ) (P : MvPolynomial (Fin 2) ℝ),
    p.natDegree ≤ 5 → q.natDegree ≤ 5 → P.totalDegree ≤ 2 →
    (components (test p q P)).Finite ∧ (components (test p q P)).ncard ≤ 107

/-- The same numerical bound using the two oriented sheets of the curve. -/
def Period107 : Prop :=
  ∀ (p q : Polynomial ℝ) (P : MvPolynomial (Fin 2) ℝ),
    p.natDegree ≤ 5 → q.natDegree ≤ 5 → P.totalDegree ≤ 2 →
    let s := {x | p.eval x ∈ Ioo 0 1 ∧
      MvPolynomial.eval ![x, SharpPeriods.Legendre.oval (p.eval x) (q.eval x)] P = 0}
    (components s).Finite ∧ (components s).ncard ≤ 107

end LegendreBound
