module

public import PeriodSchmidSplit.Opposition

@[expose] public section

/-!
# The linear algebra of the rescaled pure limit
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}



structure Claims : Prop where
  operator : ∀ {r n : ℕ} {P : Pieces r n} {D A B : Mat r},System P D A B →
    bracket (P.T B) (P.R A)=0 ∧ Commute (invariant P A) A ∧ Commute (invariant P A) B
  flag : ∀ {r n : ℕ} {P : Pieces r n} {D A B : Mat r} {E : Type} [AddCommGroup E] [Module ℂ E]
    {k : ℤ} (S : Grade P D A B E k) (p : ℤ),IsCompl (S.upper p) (S.lower (p-k))

theorem verified : Claims := ⟨fun h => ⟨h.normal.1,h.commutes⟩,fun S => S.opposed⟩


end SharpPeriods.SchmidSplit
