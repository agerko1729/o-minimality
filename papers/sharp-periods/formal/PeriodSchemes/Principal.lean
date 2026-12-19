module

public import PeriodSchemes.Away

@[expose] public section

/-!
# Restricting scheme morphisms to principal open neighborhoods
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

variable {R : Type} [CommRing R] [Algebra ℂ R] {X Y : Space}
  (u : affine R ⟶ Y) (f : X ⟶ Y)

def Inside (d : R) := range (principal d ≫ u).left ⊆ range f.left

theorem inside_iff (d : R) : Inside u f d ↔
    (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R)) ⊆ u.left ⁻¹' range f.left := by
  rw [← principal_range]
  constructor
  · rintro h _ ⟨x,rfl⟩; exact h ⟨x,rfl⟩
  rintro h _ ⟨x,rfl⟩; exact h ⟨x,rfl⟩

variable [IsOpenImmersion f.left]

theorem exists_inside (x : PrimeSpectrum R) (hx : u.left x ∈ range f.left) :
    ∃ d, Inside u f d ∧ x ∈ PrimeSpectrum.basicOpen d := by
  have ho := (IsOpenImmersion.isOpen_range f.left).preimage u.left.continuous
  obtain ⟨_,⟨d,rfl⟩,hd,hs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx ho
  exact ⟨d,(inside_iff _ _ _).mpr hs,hd⟩

def restrict (d : R) (h : Inside u f d) : affine (Away d) ⟶ X := lift f (principal d ≫ u) h

theorem restrict_fac (d : R) (h : Inside u f d) : restrict u f d h ≫ f = principal d ≫ u :=
  lift_fac _ _ _

def applyAt (v : affine R ⟶ Y) (x : Character R) : Point Y := specMap x ≫ v

theorem restrict_at {d : R} (h : Inside u f d) (x : window d) :
    along f (applyAt (restrict u f d h) (extend d x)) = applyAt u x.val := by
  unfold along applyAt
  rw [Category.assoc,restrict_fac,← Category.assoc,principal_fac]

theorem range_iff (x : Character R) :
    applyAt u x ∈ range (along f) ↔ ∃ d, Inside u f d ∧ x ∈ window d := by
  constructor
  · intro hx
    obtain ⟨d,hd,hv⟩ := exists_inside u f _ ((origin_mem f _).mp hx)
    exact ⟨d,hd,(principal_mem d x).mp ((principal_range d).symm ▸ hv)⟩
  rintro ⟨d,h,hd⟩
  exact ⟨_,restrict_at u f h ⟨x,hd⟩⟩
end SharpPeriods.Schemes
