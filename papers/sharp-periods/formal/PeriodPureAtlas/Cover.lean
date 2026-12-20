module

public import PeriodPureAtlas.Region

@[expose] public section

/-! # Scheme-theoretic range conditions for two affine charts and their overlap -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureAtlas
open Schemes

open PureSpan
variable {X Y : Space} {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]

/-- An affine presentation by two opens with the given transition
homomorphisms. All range conditions use scheme points. -/
structure Two (X : Space) (f g : R →ₐ[ℂ] L) where
  l : affine R ⟶ X
  r : affine R ⟶ X
  o : affine L ⟶ X
  [lo : IsOpenImmersion l.left]
  [ro : IsOpenImmersion r.left]
  [oo : IsOpenImmersion o.left]
  covered : ∀x : X.left, x ∈ range l.left ∨ x ∈ range r.left
  joint : range o.left = range l.left ∩ range r.left
  wl : specMap f ≫ l = o
  wr : specMap g ≫ r = o

attribute [instance] Two.lo Two.ro Two.oo

theorem names_w : names west = {0} := by
  ext i; fin_cases i <;> simp [names]
theorem names_e : names east = {1} := by
  ext i; fin_cases i <;> simp [names]
theorem names_j : names joint = {0,1} := by
  ext i; fin_cases i <;> simp [names]

namespace Two
variable {f g : R →ₐ[ℂ] L} (A : Two X f g)
def cover : Cover X 2 where
  chart := ![⟨.of R,A.l⟩,⟨.of R,A.r⟩]
  covers x := (A.covered x).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)

theorem w_range : range A.l.left = A.cover.sectionAt (names west) := by
  ext x
  rw [names_w]
  change _ ↔ x ∈ A.cover.sectionAt {0}
  rw [Cover.mem_section]
  simp [cover,Chart.support]
  rfl

theorem e_range : range A.r.left = A.cover.sectionAt (names east) := by
  ext x
  rw [names_e]
  change _ ↔ x ∈ A.cover.sectionAt {1}
  rw [Cover.mem_section]
  simp [cover,Chart.support]
  rfl

theorem j_range : range A.o.left = A.cover.sectionAt (names PureSpan.joint) := by
  rw [A.joint,names_j]
  ext x
  change _ ↔ x ∈ A.cover.sectionAt {0,1}
  rw [Cover.mem_section]
  simp [cover,Chart.support]
  rfl

end Two
end SharpPeriods.PureAtlas
