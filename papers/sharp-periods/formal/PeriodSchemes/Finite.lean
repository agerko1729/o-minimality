module

public import PeriodSchemes.Principal
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

@[expose] public section

/-!
# Finite principal neighborhoods and finite closed-locus equations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open TopologicalSpace

variable {R : Type} [CommRing R] [Algebra ℂ R] [IsNoetherianRing R]
  {X Y : Space} (u : affine R ⟶ Y) (f : X ⟶ Y) [IsOpenImmersion f.left]

omit [Algebra ℂ R] in
theorem finite_basic {W : Set (PrimeSpectrum R)} (hW : IsOpen W) :
    ∃ S : Finset R, ∀ x, x ∈ W ↔ ∃ d ∈ S, x ∈ PrimeSpectrum.basicOpen d := by
  obtain ⟨S,hs⟩ := PrimeSpectrum.isCompact_isOpen_iff.mp ⟨NoetherianSpace.isCompact W,hW⟩
  refine ⟨S,fun x => ?_⟩
  rw [← hs,mem_compl_iff,PrimeSpectrum.mem_zeroLocus]
  simp [PrimeSpectrum.mem_basicOpen,Set.subset_def]

theorem finite_cover : ∃ S : Finset R, (∀ d ∈ S, Inside u f d) ∧
    ∀ x : Character R, applyAt u x ∈ range (along f) ↔ ∃ d ∈ S, x ∈ window d := by
  obtain ⟨S,hS⟩ := finite_basic ((IsOpenImmersion.isOpen_range f.left).preimage u.left.continuous)
  have he (d : R) (hd : d ∈ S) : Inside u f d :=
    (inside_iff u f d).mpr (fun z hz => (hS _).mpr ⟨d,hd,hz⟩)
  refine ⟨S,he,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨d,hd,h⟩ := (hS (origin (specMap x))).mp ((origin_mem f _).mp hx)
    exact ⟨d,hd,(principal_mem d x).mp ((principal_range d).symm ▸ h)⟩
  rintro ⟨d,hd,h⟩
  exact (range_iff _ _ _).mpr ⟨d,he d hd,h⟩

theorem finite_equations {T : Set Y.left} (hT : IsClosed T) :
    ∃ S : Finset R, ∀ x : Character R, origin (applyAt u x) ∈ T ↔ ∀ d ∈ S, x d = 0 := by
  obtain ⟨S,hS⟩ := finite_basic (hT.isOpen_compl.preimage u.left.continuous)
  refine ⟨S,fun x => ?_⟩
  have h := hS (origin (specMap x))
  have hm (d : R) : (show PrimeSpectrum R from origin (specMap x)) ∈ PrimeSpectrum.basicOpen d ↔ x d ≠ 0 := by
    change d ∉ (show PrimeSpectrum R from origin (specMap x)).asIdeal ↔ _
    rw [character_ideal]
    rfl
  simp only [hm] at h
  change origin (applyAt u x) ∉ T ↔ _ at h
  simpa using not_congr h
end SharpPeriods.Schemes
