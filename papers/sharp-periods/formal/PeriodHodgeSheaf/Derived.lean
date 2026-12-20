module

public import PeriodHodgeSheaf.Leading
public import PeriodHodgeSheaf.Comparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

@[expose] public section

/-!
# Comparison from a shifted de Rham realization
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

open AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M)

variable (K : CochainComplex (Sheaves X) ℤ) (i : ℤ)

attribute [local instance] HasDerivedCategory.standard

/-- The sheaf in degree `i`. A smooth perverse sheaf on a
stratum of complex dimension `d` has `i = -d`. -/
abbrev placed (i : ℤ) (B : Sheaves X) : CochainComplex (Sheaves X) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) i).obj B

abbrev Realization (B : Sheaves X) :=
  DerivedCategory.Q.obj (placed i B) ≅ DerivedCategory.Q.obj K

/-- Take ordinary cohomology of an isomorphism in the derived
category, with the two degree conventions made explicit. -/
def inDegree {B : Sheaves X} (e : Realization K i B) : B ≅ K.homology i :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) i B).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors _ i).app (placed i B)).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app K

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

namespace Leading

variable {F K i} (L : Leading F K i)

def solutionsIso {B : Sheaves X} (e : Realization K i B) : B ≅ (solutions F).sheaf :=
  inDegree K i e ≪≫ L.homology

variable {V : Points X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {A : Rule V}

/-- The comparison in a smooth mixed Hodge realization gives an
isomorphism on the actual fibers that respects flat transport.
No choice of fundamental solutions enters the realization. -/
def comparison (a : A.System) (e : Realization K i A.sheaf) : Comparison A.atPoint F :=
  compare F a (L.solutionsIso e)

end Leading

end SharpPeriods.HodgeSheaf
