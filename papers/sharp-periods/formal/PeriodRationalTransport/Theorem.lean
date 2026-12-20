module

public import PeriodRationalTransport.Relations

@[expose] public section

/-!
# Transfer theorems for horizontal local systems on a smooth scheme
-/

namespace SharpPeriods.RationalTransport

open Set Function Filter AlgebraicBundle AlgebraicGeometry

set_option autoImplicit false

noncomputable section

open scoped AlgebraicGeometry Schemes

def Claims : Prop :=
  ∀ (X : Schemes.Space) [Smooth X.hom] (M N : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    (F : Connection M) (G : Connection N),
    (∀ e, (Intertwines F G e ↔ Preserves F G e) ∧ (Preserves F G e ↔ Continuous (space F G e))) ∧
    (Nonempty (Iso F G) → (Quasi F ↔ Quasi G)) ∧
    (Nonempty (Factor F G) → Rational F → RegularSingular G → Rational G ∧ DefinableFrames G)

theorem verified : Claims := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ => ⟨intertwines_iff,preserves_iff⟩,fun ⟨e⟩ => e.quasi_iff,fun ⟨e⟩ hf hg => ⟨e.rational hf hg,e.frames hf hg⟩⟩

end
end SharpPeriods.RationalTransport
