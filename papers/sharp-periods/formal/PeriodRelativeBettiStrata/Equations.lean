module

public import PeriodRelativeBettiStrata.Project

@[expose] public section

/-!
# Tests for the existence of complex solutions to equations and inequations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Topology MvPolynomial
open scoped Classical AffineRings

variable {R σ α β : Type} [CommRing R] [Algebra ℂ R]

abbrev vars (R : Type) [CommRing R] (n : ℕ) := MvPolynomial (Fin n) R
abbrev base (R σ : Type) [CommRing R] [Algebra ℂ R] := IsScalarTower.toAlgHom ℂ R (MvPolynomial σ R)
abbrev chart (x : Pt R) (u : σ → ℂ) := aevalTower x u

theorem chart_base (x : Pt R) (u : σ → ℂ) : (chart x u).comp (base R σ) = x :=
  AlgHom.ext fun a => eval₂_C _ _ a

@[simp] theorem chart_X (x : Pt R) (u : σ → ℂ) (i : σ) : chart x u (X i) = u i := eval₂_X _ _ _

theorem chart_all (y : Pt (MvPolynomial σ R)) : chart (y.comp (base R σ)) (y ∘ X) = y :=
  MvPolynomial.algHom_ext' (chart_base _ _) (fun i => chart_X _ _ i)

variable [Algebra.FiniteType ℂ R] [Finite σ] [Finite α] [Finite β]
  (u : α → MvPolynomial σ R) (v : β → MvPolynomial σ R)

theorem equations : Decides (fun x : Pt R => ∃ z : σ → ℂ,
    (∀ i, chart x z (u i) = 0) ∧ ∀ j, chart x z (v j) ≠ 0) := by
  let Q := MvPolynomial σ R
  let O (t : Q) := (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum Q))
  let U := (⋂ i, (O (u i))ᶜ) ∩ ⋂ j, O (v j)
  have ho : IsLocallyClosed U :=
    (isClosed_iInter fun i => (PrimeSpectrum.basicOpen (u i)).isOpen.isClosed_compl).isLocallyClosed.inter
      (isOpen_iInter_of_finite fun j => (PrimeSpectrum.basicOpen (v j)).isOpen).isLocallyClosed
  have hc : IsConstructible U :=
    (IsConstructible.iInter fun _ => PrimeSpectrum.isConstructible_basicOpen.compl).inter
      (IsConstructible.iInter fun _ => PrimeSpectrum.isConstructible_basicOpen)
  have he (y : Pt Q) : origin y ∈ U ↔ (∀ i, y (u i) = 0) ∧ (∀ j, y (v j) ≠ 0) := by
    simp [U,O,origin_test]
  let _ : Algebra.FiniteType ℂ Q := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have h : (base R σ).toRingHom.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr inferInstance
  have hh := project (base R σ) h U ho hc
  have eq (x : Pt R) : (∃ y : Pt Q, origin y ∈ U ∧ y.comp (base R σ) = x) ↔
      ∃ z : σ → ℂ, (∀ i, chart x z (u i) = 0) ∧ ∀ j, chart x z (v j) ≠ 0 := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y ∘ X,by rw [chart_all];exact (he y).mp hy⟩
    · rintro ⟨z,hz⟩
      exact ⟨chart x z,(he _).mpr hz,chart_base _ _⟩
  obtain ⟨s,hs⟩ := hh
  exact ⟨s,fun x y he => (propext (eq x)).symm.trans ((hs x y he).trans (propext (eq y)))⟩

end SharpPeriods.RelativeBetti.Strata
