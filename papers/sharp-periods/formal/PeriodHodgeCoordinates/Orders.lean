module

public import PeriodHodgeCoordinates.Initial

@[expose] public section

/-!
# Polynomial representatives of every infinitesimal order
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}
variable (x : Pt R) (t : Fin n → R)

theorem coordinate (i : Fin n) : Initial x t 1 (center x t i) := by
  refine ⟨MvPolynomial.X i,fun _ _ => by simp,?_,?_⟩
  · rw [realize,RationalEtale.read,MvPolynomial.aeval_X,pow_one]
    exact centered x t i
  simp [realize,RationalEtale.read]

theorem linear {a : R} (h : a ∈ Ideal.span (range (center x t))) : Initial x t 1 a := by
  induction h using Submodule.span_induction with
  | mem b h => obtain ⟨i,rfl⟩ := h; exact coordinate _ _ i
  | zero => exact Initial.higher (by simp)
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c b _ h => exact (Initial.constant x t c).mul h

variable [Algebra.Smooth ℂ R] {d : Fin n → Derivation ℂ R R} (ht : Variation.Coordinates t d)
include ht

theorem first_order {a : R} (ha : a ∈ m x) : Initial x t 1 a := by
  obtain ⟨s,hs,z,hz,rfl⟩ := Submodule.mem_sup.mp (parameters x t ht ha)
  exact (linear x t hs).add (Initial.higher hz)

theorem initial (k : ℕ) {a : R} (ha : a ∈ m x ^ k) : Initial x t k a := by
  induction k generalizing a with
  | zero => exact Initial.constant ..
  | succ k ih =>
    rw [pow_succ] at ha
    exact Submodule.mul_induction_on ha (fun _ hu _ hv => (ih hu).mul (first_order x t ht hv))
      (fun _ _ hu hv => hu.add hv)

end SharpPeriods.HodgeCoordinates
