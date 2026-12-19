module

public import PeriodLeray.Principal

@[expose] public section

/-! # Descent on a principal affine subcover -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs
namespace SharpPeriods.Leray

variable {m l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    (A : Covering l K) (f : Fin m → Fin l)

theorem verified (hf : Injective f) (h : PrincipalCorners A (kept f) (deleted f)) :
    Acyclic A (deleted f) ∧ ∀ k, Bijective (Refinement.induced A f k) :=
  ⟨(h.exact.rows (splits f) (upper f)).acyclic (upper f),principal f hf h⟩

end SharpPeriods.Leray
