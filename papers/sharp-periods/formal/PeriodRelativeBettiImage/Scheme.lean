module

public import PeriodRelativeBettiImage.Derived
public import PeriodRelativeBettiImage.Tubes
public import PeriodRelativeBettiImage.AffineCover
public import PeriodRelativeBetti.Derived

@[expose] public section

/-!
# The relative derived direct image for finite type complex scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)

abbrev image := pairImage (map p) (map f)
abbrev cohomology (k : ℕ) := (DerivedImage.cohomology (space S) k).obj (image p f)

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion f.left]

/-- The genuine relative derived image has a singular cochain
model even if the family is not locally trivial. -/
def scheme [LocallyOfFiniteType S.hom] :
    image p f ≅ (DerivedImage.Q (space S)).obj (DerivedImage.positive (family p f).cochainSheaves) :=
  derived (map p) (map f) (Schemes.closed_embedding f) (covered_scheme _) (basis_scheme f) ≪≫
    (DerivedImage.positiveQuasi (tubeSheaves p f).hom (ha := iso_quasi (tubeSheaves p f))).symm

def schemeCohomology [LocallyOfFiniteType S.hom] (k : ℕ) :
    cohomology p f k ≅ (family p f).cochainSheaves.homology k :=
  (DerivedImage.cohomology (space S) k).mapIso (scheme p f) ≪≫
    DerivedImage.positiveCohomology (family p f).cochainSheaves k

def localSystem [LocallyOfFiniteType S.hom] (k : ℕ) (hb : (family p f).Trivializes) :
    cohomology p f k ≅ ((family p f).rule k).sheaf :=
  schemeCohomology p f k ≪≫ (family p f).cohomologySheaf k hb (contracts_scheme S)

variable [Smooth S.hom] (k : ℕ) (hb : (family p f).Trivializes)
  {M : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (D : AlgebraicBundle.Connection M) {d : ℤ}

/-- On a smooth stratum, apply the supplied Riemann–Hilbert
comparison to the actual derived direct image. -/
def fromImage (e : AnalyticDR.Realizes D (cohomology p f k) d) :
    HodgeComparison.Comparison ((family p f).rule k).atPoint D :=
  HodgeSheaf.compare D ((family p f).system k hb (contracts_scheme S).joins)
    ((localSystem p f k hb).symm ≪≫ AnalyticDR.sheafIso D e)

include hb in
theorem realizable (n : ℤ) :
    Nonempty (AnalyticDR.Realizes D (cohomology p f k) n) ↔
      Nonempty (HodgeComparison.Comparison ((family p f).rule k).atPoint D) := by
  refine ⟨fun ⟨e⟩ => ⟨fromImage p f k hb D e⟩,fun ⟨C⟩ => ?_⟩
  exact ⟨AnalyticDR.realize D n (localSystem p f k hb ≪≫ HodgeSheaf.Rule.ofFiber C.toDR C.flat)⟩

end SharpPeriods.RelativeBetti.Image
