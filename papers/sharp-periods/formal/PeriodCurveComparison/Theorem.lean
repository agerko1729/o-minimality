module

public import PeriodCurveComparison.Surjection

@[expose] public section

/-!
# Algebraic comparison in degrees zero and one on a punctured affine line
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open AlgebraicBundleLine (Cut)

/-- The comparison in Čech coordinates. The local domains in the
cover and the components of their intersection are contractible.
Primitives determine the overlap cocycle by subtraction, with the
horizontal sections on the two domains accounting for coboundaries. -/
structure Claims : Prop where
  algebraic : ∀ (s : Finset ℂ) (f : ℂ → ℂ),
    Converse.Def Boxes.Leaves (Graph s f) → AnalyticOnNhd ℂ f (line s) → Regular s f
  rationality : ∀ (s : Finset ℂ) (r : ℕ) (A : ℂ → Mat r) (b y : ℂ → Vector r),
    Nilpotent s A → Rational s b → Solves A (line s) b y → Rational s y
  primitive : ∀ (s : Finset ℂ) (C : Cut s) (r : ℕ) (A : ℂ → Mat r) (b : ℂ → Vector r),
    Hol A (line s) → Rational s b → ∀ u z, z ∈ C.U u → ∀ v, ∃ y, Solves A (C.U u) b y ∧ y z = v
  descend : ∀ (s : Finset ℂ) (C : Cut s) (r : ℕ) (A : ℂ → Mat r) (b x y : ℂ → Vector r),
    Nilpotent s A → Rational s b → Solves A (C.U true) b x → Solves A (C.U false) b y →
    (∀ i, x (C.sample i) = y (C.sample i)) →
    ∃ w, Rational s w ∧ Solves A (line s) b w ∧ EqOn w x (C.U true) ∧ EqOn w y (C.U false)
  surject : ∀ (s : Finset ℂ) (C : Cut s) (r : ℕ) (A : ℂ → Mat r), Hol A (line s) →
    ∀ v : Data s r, ∃ b x y, Rational s b ∧ Solves A (C.U true) b x ∧ Solves A (C.U false) b y ∧
      ∀ i, x (C.sample i) - y (C.sample i) = v i

theorem verified : Claims where
  algebraic _ _ := regular_of_definable
  rationality _ _ _ _ _ := Nilpotent.rational
  primitive _ C _ _ _ := primitives C
  descend _ C _ _ _ _ _ h hb hx hy := descent C h hb hx hy
  surject _ C _ _ := periods C

end SharpPeriods.CurveComparison
