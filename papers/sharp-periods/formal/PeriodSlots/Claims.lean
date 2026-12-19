module

public import PeriodSlots.Template
public import PeriodSlots.Complex
public import PeriodSlots.Applications

@[expose] public section

/-!
# The affine complexity estimates for polynomial data
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

def ExpansionClaims :=
  (∀ L h d, count L h d = L*(h+d).choose h ∧ complexCount L h d = 2*L*(h+d).choose h) ∧
  (∀ L h d (p : Fin L → CPoly h), (∀ i, (p i).totalDegree ≤ d) →
    complexPolynomials (d := d) (complexSlots p) = p) ∧
  ∀ L h d a b k s n (σ : Fin (count L h d) → Fin n) (τ : Fin h → Fin n),
    count L h d ≤ a → n ≤ b+a+h →
    let M := s+b+h+a+d+k+2
    let N := 16*M^4
    (∃ p : Fin L → PolynomialTree n, s+a*(M+2)+(∑ i, Tree.written (p i)) ≤ N ∧
      ∀ i, Tree.allowed (p i) ∧ (p i).nodes ≤ N ∧ (p i).exponent ≤ d ∧
        ∀ z, eval z (p i).poly = occurrence (d := d) σ τ i z) ∧
    ∀ U : Set (RealSpace (n+L)), TemplateBound U s → TemplateBound (plug (d := d) σ τ ⁻¹' U) N

theorem expansion_verified : ExpansionClaims :=
  ⟨fun _ _ _ => ⟨rfl,complexCount_eq ..⟩,fun _ _ _ p h => complex_slots p h,
    fun _ _ _ _ _ _ _ _ σ τ hc hn => ⟨expansion hc hn σ τ,fun _ h => expanded_template hc hn σ τ h⟩⟩

def Claims :=
  ExpansionClaims ∧ PriceClaims ∧ ∀ b a d (M : Map b a) (s : Finset (RPoly b)),
    M.degrees d → testBudget (M.tests s) ≤ testBudget s + 2*a*(d+2)

theorem verified : Claims :=
  ⟨expansion_verified,prices_verified,fun _ _ _ M s hm => M.budget s hm⟩

end SharpPeriods.Slots
