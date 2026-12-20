module

public import PeriodSpecialization.Curve

@[expose] public section

/-!
# The local specialization and curve criterion
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function

set_option autoImplicit false

noncomputable section

/-- The strictness and existence assertions for extensions are
conditions on filtered algebraic differential modules. -/
structure Claims : Prop where
  lattice :
    ∀ (R N M : Type) [CommRing R] [IsNoetherianRing R]
      [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
      (E : EulerOp R N) (D : EulerOp R M) (f : N →ₗ[R] M),
      Morphism E D f → Puncture D.t f → FiniteOn D.t M → Residual D →
      Nonempty (Filtered E) → Nonempty (Nearby.Interval D)
  graph :
    ∀ (R N : Type) [CommRing R] [AddCommGroup N] [Module R N]
      (E : EulerOp R N) (G : Graph E), G.Admissible → Nonempty (Filtered E)
  mixed :
    ∀ (R M : Type) [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
      (D : EulerOp R M), Weighted D → FiniteOn D.t M → Residual D → Nearby.Regular D
  curves :
    ∀ (K : Type) [CommRing K] [Algebra ℂ K] (n r : ℕ) (u : Fin n → K)
      (Y : Fin n → Matrix (Fin r) (Fin r) K), Extends u Y → CurveTest.Test u Y

theorem verified : Claims where
  lattice _ _ _ _ _ _ _ _ _ _ _ _ h hp hr hd S := ⟨S.some.interval h hp hr hd⟩
  graph _ _ _ _ _ _ G h := ⟨G.filtered h⟩
  mixed _ _ _ _ _ _ _ h hr hd := h.extension.regular hr hd
  curves _ _ _ _ _ u Y h := test u Y h

end
end SharpPeriods.Specialization
