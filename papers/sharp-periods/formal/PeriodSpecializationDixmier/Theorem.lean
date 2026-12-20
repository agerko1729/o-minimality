module

public import PeriodSpecializationDixmier.Algebraic

@[expose] public section

/-!
# Algebraicity over uncountable algebraically closed fields
-/

namespace SharpPeriods.SpecializationDixmier

open Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

structure Claims : Prop where
  spectrum : ∀ (K M : Type) [Field K] [IsAlgClosed K] [Uncountable K] [AddCommGroup M] [Module K M]
    [Nontrivial M] (_ : Covered K M) (E : Module.End K M), ∃ c, ¬ Bijective (difference E c)
  annihilator : ∀ (K M : Type) [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [AddCommGroup M] [Module K M] (n : ℕ) (P : Weyl K n M) (E : Module.End K M), P.Invariant E →
      P.Holonomic → ∃ l : List K, (∀ c ∈ l, E.HasEigenvalue c) ∧ factors E l = 0

theorem verified : Claims where
  spectrum _ _ _ _ _ _ _ _ h E := spectrum h E
  annihilator _ _ _ _ _ _ _ _ _ P E h hp := annihilator P E h hp

end
end SharpPeriods.SpecializationDixmier
