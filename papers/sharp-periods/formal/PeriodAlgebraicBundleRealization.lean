module

public import PeriodAlgebraicBundleRealization.Arithmetic

@[expose] public section

/-! # Dense algebraic Gauss–Manin realizations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleDiagram AlgebraicBundleCut Subcover

def Claims : Prop :=
  ∀ (K : Type) [CommRing K] [Algebra ℂ K] [IsDomain K]
    (G : Diagram.Shape) (S : Rings K G) (k : ℕ),
    (∀ [Algebra.FiniteType ℂ K] [∀i,Algebra.Smooth ℂ (S.R i)],
      ∃ a : K,a ≠ 0 ∧ ∀ b,a ∣ b → Algebra.IsStandardSmooth ℂ (Loc b) ∧ Model S (put ℂ b) k) ∧
    (∀ [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)] (A : Ready S k),
      FreeConnection.Arithmetic A.D (connection A))

theorem verified : Claims := by
  intro K _ _ _ G S k
  constructor
  · intro _ _;exact dense S k
  · intro _ _ A;exact arithmetic A

end SharpPeriods.AlgebraicBundleRealization
