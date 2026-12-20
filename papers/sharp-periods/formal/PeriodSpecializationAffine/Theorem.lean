module

public import PeriodSpecializationAffine.Glue

@[expose] public section

/-!
# The canonical rational graph filtration on a smooth affine base
-/

namespace SharpPeriods.SpecializationAffine

open Set Function SpecializationRelative SpecializationBaseChange

set_option autoImplicit false

noncomputable section

structure Claims : Prop where
  change_of_ring : SpecializationBaseChange.Claims
  affine : ∀ {R M : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (F : FormalConnection.Flat R M) (g : R),
    IsReduced R ∧ Uniform (canonical g F) ∧ ∀ A : KM F g, A.V = tensor M (functions g) ∧ Uniform A
  strict : ∀ {R M : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (F : FormalConnection.Flat R M) (g : R) (A : KM F g) (L : ℕ → Submodule R M),
    Antitone L → (∀ j,Saturated g (L j)) →
    ∀ a : ℚ,0 < a → BijOn (target M g) (↑(A.V a ⊓ flag L)) (↑(A.V (a+1) ⊓ flag L))

theorem verified : Claims where
  change_of_ring := SpecializationBaseChange.verified
  affine F g := ⟨reduced,uniform (canonical g F),fun A => ⟨formula A,uniform A⟩⟩
  strict := by
    intro R M _ _ _ _ _ _ _ F g A L hl hs a ha
    have _ := reduced (R := R)
    exact bijective A (saturated_zero g) L hl hs ha

end
end SharpPeriods.SpecializationAffine
