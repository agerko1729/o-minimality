module

public import PeriodArithmeticPullback.Open

@[expose] public section

/-!
# Global arithmeticity of a regular realization from generic Betti data
-/

namespace SharpPeriods.ArithmeticPullback

open Set Function Filter AlgebraicBundle AffineArithmetic

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry CategoryTheory

def Claims : Prop :=
  ∀ (X Y : Schemes.Space) [Smooth X.hom] [Smooth Y.hom] (M : X.left.Modules) (N : Y.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    (F : Connection M) (G : Connection N) (i : X ⟶ Y) [IsOpenImmersion i.left],
    DenseRange i.left → Nonempty (Identifies F G id (Schemes.along i)) →
    WeylKatz.Bundle.Global F → RegularSingular G →
    WeylKatz.Bundle.Global G ∧ Rational G ∧ DefinableFrames G

theorem verified : Claims := by
  intro _ _ _ _ _ _ _ _ _ _ F G i _ hi ⟨e⟩ hf hg
  have h := dense i hi e hf hg
  exact ⟨h,IntegralTraits.rational G h,h.frames G⟩

end
end SharpPeriods.ArithmeticPullback
