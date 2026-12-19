module

public import PeriodLocalization.Compatibility

@[expose] public section

/-! # Localization of completed de Rham sections -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham
namespace SharpPeriods.Localization

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (S : Submonoid A) (I : Ideal A) (J : Ideal B)

theorem verified (h : Sections f S I J) (n : ℕ) :
    ∃ e : AdicCompletion I (LocalizedModule S (Omega K A n)) ≃+ Completed K J n,
      ∀ r x v, Adic.Lifts I r x v → Adic.Lifts J r (e x) (h.finite n v) :=
  ⟨h.complete n,fun _ _ _ hx => h.reads n hx⟩

end SharpPeriods.Localization
