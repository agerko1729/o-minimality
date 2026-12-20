module

public import PeriodRelativeBettiImage.Mayer
public import PeriodRelativeBettiImage.PairQuasi
public import PeriodRelativeBettiImage.Resolution
public import PeriodRelativeBettiImage.Restriction

@[expose] public section

/-!
# The derived direct image of a closed topological pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

attribute [local instance] HasDerivedCategory.standard

variable {X Y S : TopCat.{0}} (p : X ⟶ S) (i : Y ⟶ X) (Z : Set X)

theorem covered_quasi (h : Covered Z) (U : Opens X) : QuasiIso ((on U).map (into (pre Z))) :=
  PairMap.quasi _ (PairMap.top_exact Z h U le_top) (local_injective Z)

theorem direct_quasi (h : Covered Z) : QuasiIso (comparisonMap Z p) :=
  quasi_direct p _ (covered_quasi Z h)

abbrev cochainImage := (sheafN S).obj ((directN p).obj (pre (range i)))

/-- The right derived direct image of the shifted cone of the
restriction from the constant sheaf to the pushed constant sheaf. -/
abbrev pairImage := DerivedImage.relativeImage p (restrict i)

variable (hi : Topology.IsClosedEmbedding i) (hV : Covered (range i)) (hB : Basis (range i))

/-- The comparison is induced by the singular resolution of
relative constants and the map from the neighborhood cochains
to the sections of that resolution. -/
def derived : pairImage p i ≅ (DerivedImage.Q S).obj (DerivedImage.positive (cochainImage p i)) := by
  let _ := restrict_epi i hi
  let _ := resolution_quasi i hB
  exact DerivedImage.kernelNat p _ (restrict i) (covered_flasque _ hV) (resolution i) ≪≫
    (DerivedImage.positiveQuasi (comparisonMap (range i) p) (ha := direct_quasi p (range i) hV)).symm

def derivedCohomology (n : ℕ) :
    (DerivedImage.cohomology S n).obj (pairImage p i) ≅ (cochainImage p i).homology n :=
  (DerivedImage.cohomology S n).mapIso (derived p i hi hV hB) ≪≫
    DerivedImage.positiveCohomology (cochainImage p i) n

end SharpPeriods.RelativeBetti.Image
