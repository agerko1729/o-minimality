module

public import PeriodRelativeBettiRational.Resolution
public import PeriodRelativeBettiImage.Scheme

@[expose] public section

/-!
# The rational relative derived direct image is computed by singular cochains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set AlgebraicGeometry
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

section

variable {X Y S : TopCat.{0}} (p : X ⟶ S) (i : Y ⟶ X)

abbrev cochainImage := (sheafN S).obj ((directN p).obj (pre (range i)))
abbrev pairImage := relativeImage p (restrict i)

variable (hi : Topology.IsClosedEmbedding i) (hV : Image.Covered (range i)) (hB : Image.Basis (range i))

def derived : pairImage p i ≅ (Q S).obj (positive (cochainImage p i)) := by
  let _ := restrict_epi i hi
  let _ := resolution_quasi i hB
  exact kernelNat p (restrict i) (resolved (range i)) (Image.resolved (range i)) (incl (range i))
    (proj (range i)) (incl_proj (range i)) (Image.covered_flasque _ hV) (resolution i) ≪≫
    (positiveQuasi (comparisonMap (range i) p) (ha := direct_quasi (range i) p hV)).symm

end

variable {X Y S : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X)

abbrev image := pairImage (Image.map p) (Image.map i)
abbrev higher (k : ℕ) := (cohomology (Image.space S) k).obj (image p i)
abbrev model := cochainImage (Image.map p) (Image.map i)

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]

/-- A resolution of the actual right derived direct image of
the rational relative constant complex. -/
def scheme : image p i ≅ (Q (Image.space S)).obj (positive (model p i)) :=
  derived _ _ (Schemes.closed_embedding i) (Image.covered_scheme _) (Image.basis_scheme i)

def schemeCohomology (k : ℕ) : higher p i k ≅ (model p i).homology k :=
  (cohomology _ k).mapIso (scheme p i) ≪≫ positiveCohomology (model p i) k

end SharpPeriods.RelativeBetti.Rational
