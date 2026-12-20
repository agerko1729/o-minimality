module

public import PeriodRelativeBettiGeometric.Piece
public import PeriodAlgebraicBundle.Atlas

@[expose] public section

/-!
# Integral affine sites for Noetherian induction
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open SharpPeriods.RelativeBetti.Geometric

variable {S : Schemes.Space}

/-- An immersed integral affine scheme, with its coordinate algebra. -/
structure Site (S : Schemes.Space) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra ℂ R]
  [finite : Algebra.FiniteType ℂ R]
  [domain : IsDomain R]
  enter : Schemes.affine R ⟶ S
  [imm : IsImmersion enter.left]

attribute [instance] Site.ring Site.alg Site.finite Site.domain Site.imm

namespace Site
variable (A : Site S)
abbrev space := Schemes.affine A.R
def support := range A.enter.left

theorem nonempty : A.support.Nonempty :=
  ⟨A.enter.left (⟨⊥,inferInstance⟩ : PrimeSpectrum A.R),mem_range_self _⟩

def piece [Smooth A.space.hom] : Piece S where
  space := A.space
  enter := A.enter
  nonempty := A.nonempty

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] [IsDomain B]
    (f : Schemes.affine B ⟶ A.space) [IsOpenImmersion f.left]

def sub : Site S where
  R := B
  enter := f ≫ A.enter
  imm := inferInstanceAs (IsImmersion (f.left ≫ A.enter.left))

theorem sub_open : ∃ U : Set S.left, IsOpen U ∧ (A.sub f).support = U ∩ A.support := by
  obtain ⟨U,hU,he⟩ := A.enter.left.isEmbedding.isInducing.isOpen_iff.mp
    (IsOpenImmersion.isOpen_range f.left)
  refine ⟨U,hU,?_⟩
  change range (f ≫ A.enter).left = _
  rw [range_comp_left,← he,image_preimage_eq_inter_range]
  rfl

theorem sub_inside : (A.sub f).support ⊆ A.support := by
  obtain ⟨U,_,e⟩ := A.sub_open f
  rw [e]; exact inter_subset_right

end Site

end SharpPeriods.GeometricStrata
