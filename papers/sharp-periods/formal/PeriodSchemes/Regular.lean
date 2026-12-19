module

public import PeriodSchemes.Boundary
public import PeriodSchemes.Projection
public import PeriodSchemes.Overlap
public import PeriodCech.ComplexGluing

@[expose] public section

/-!
# Regular gluing for a finite cover of an arbitrary scheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cech (ComplexGluing)

variable {X Y : Space} {m : ℕ} (C : Cover X m)

abbrev Frame := ∀ i, AffineRings.Affine (C.chart i).ring

def Cover.frame [LocallyOfFiniteType X.hom] : Frame C := fun _ => AffineRings.affine _

namespace Frame

variable {C} (E : Frame C) {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K) (B : AffineRings.Affine K) (f : Y ⟶ X) [IsClosedImmersion f.left]

/-- Scheme-theoretic transitions yield the regular gluing of
complex points, including the indicated boundary and parameter.
This construction does not require an affine diagonal. -/
def complex : ComplexGluing B.number m where
  dim i := (E i).number
  domain i := values (E i) ⊥
  part i := values (E i) (sectionCut f (C.chart i).enter).some.ideal
  inside _ := values_sub _ _
  param i := (C.chart i).param (E i) p B
  total i _ hx := by
    obtain ⟨x,_,rfl⟩ := hx
    exact ⟨_,((C.chart i).param_iff (E i) p B x _).mpr rfl⟩
  change i j := (C.chart i).changes (C.chart j) (E i) (E j)
  reflexive i _ hx := by
    obtain ⟨x,_,rfl⟩ := hx
    exact (Chart.identifies _ _ _ _ _ _).mpr rfl
  symmetric i j _ _ hx h := by
    obtain ⟨x,_,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := (Chart.changes_iff _ _ _ _ _ _).mp h
    exact (Chart.identifies _ _ _ _ _ _).mpr hy
  transitive i j k _ _ _ hx h g := by
    obtain ⟨x,_,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := (Chart.changes_iff _ _ _ _ _ _).mp h
    obtain ⟨z,hz,rfl⟩ := (Chart.changes_iff _ _ _ _ _ _).mp g
    exact (Chart.identifies _ _ _ _ _ _).mpr (hz.trans hy).symm
  base i j _ _ _ hx h g := by
    obtain ⟨x,_,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := (Chart.changes_iff _ _ _ _ _ _).mp h
    rw [Chart.param_iff,hy]
    exact (Chart.param_iff _ _ _ _ _ _).mp g
  pair i j _ _ hx h := by
    obtain ⟨x,_,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := (Chart.changes_iff _ _ _ _ _ _).mp h
    rw [SectionCut.contains,SectionCut.contains]
    exact (congrArg (· ∈ range (along f)) hy.symm).to_iff

abbrev data := (E.complex p B f).real.data

end Frame
end SharpPeriods.Schemes
