module

public import PeriodSpecialization.Weights

@[expose] public section

/-!
# Specialized boundary extensions, localized with their algebraic Euler action
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function

set_option autoImplicit false

noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (D : EulerOp R M)

/-- Extension of the algebraic differential module across a boundary
equation. The comparison is an actual localization, intertwining the
Euler actions. We require Saito's positive strictness on the graph. -/
def Extension : Prop :=
  ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N) (E : EulerOp R N) (f : N →ₗ[R] M),
    IsLocalizedModule (Submonoid.powers D.t) f ∧ Morphism E D f ∧
      ∃ G : Graph E, G.Admissible

/-- Variant using pure weight quotients and compatible filtrations
in place of strictness on the mixed graph. -/
def Weighted : Prop :=
  ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N) (E : EulerOp R N) (f : N →ₗ[R] M),
    IsLocalizedModule (Submonoid.powers D.t) f ∧ Morphism E D f ∧
      ∃ G : Graph E, Nonempty (Weights (Jets.target E.t) (Jets.order G.H) G.V)

variable {D}

theorem Weighted.extension (h : Weighted D) : Extension D := by
  obtain ⟨N,i,j,E,f,hf,hE,G,⟨B⟩⟩ := h
  exact ⟨N,i,j,E,f,hf,hE,G,G.mixed B⟩

theorem Extension.interval [IsNoetherianRing R] (h : Extension D)
    (hr : FiniteOn D.t M) (hd : Residual D) : Nonempty (Nearby.Interval D) := by
  obtain ⟨N,i,j,E,f,hf,hE,G,hG⟩ := h
  exact ⟨(G.filtered hG).interval hE (puncture D.t f) hr hd⟩

theorem Extension.regular [IsNoetherianRing R] (h : Extension D)
    (hr : FiniteOn D.t M) (hd : Residual D) : Nearby.Regular D :=
  (h.interval hr hd).some.regular

end
end SharpPeriods.Specialization
