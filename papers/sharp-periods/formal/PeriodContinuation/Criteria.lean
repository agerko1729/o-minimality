module

public import PeriodContinuation.Principal
public import PeriodKatz.Theorem

@[expose] public section

/-!
# Three regular singularity criteria for single-valued period evaluations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set MvPolynomial AlgebraicChart

variable {n r : ℕ} {B : Ordinary n r} {P : CPoly n} {C : Ordinary.Numerators n r}

/-- Algebraic tests on the connection, with no input from a
fundamental matrix, a horizontal section or its graph. -/
def Regular (P : CPoly n) (C : Ordinary.Numerators n r) : Prop :=
  (∃ Y : Principal.Logarithmic P C, Y.Residues) ∨
  (∃ T : Alteration.Projective.Atlas P, T.Tame C) ∨ Nonempty (Principal.NilModel P C)

theorem regular_of_fuchs (hp : P ≠ 0) (h : B.OnPrincipal P C)
    (T : Alteration.Projective.Atlas P) (hf : T.Fuchs C) : Regular P C :=
  Or.inr (Or.inl ⟨T,T.tame_of_fuchs C hp h hf⟩)

theorem regular (hp : P ≠ 0) (h : B.OnPrincipal P C) (hc : Regular P C) : Uniform B P := by
  rcases hc with ⟨Y,hY⟩ | ⟨T,hT⟩ | N
  · exact principal (Principal.cover hp h Y hY)
  · exact principal (T.tame_cover C hp h hT)
  · exact principal (Principal.cover_of_nil hp h (Classical.choice N))

def Claims : Prop :=
  ∀ n r (B : Ordinary n r) (P : CPoly n) (C : Ordinary.Numerators n r), P ≠ 0 →
    B.OnPrincipal P C → (Regular P C → Uniform B P) ∧
      (∀ T : Alteration.Projective.Atlas P, T.Fuchs C → Uniform B P)

theorem verified : Claims :=
  fun _ _ _ _ _ hp h => ⟨regular hp h,fun T hf => regular hp h (regular_of_fuchs hp h T hf)⟩

end SharpPeriods.Continuation
