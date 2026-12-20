module

public import PeriodAnalyticDR.Complex
public import PeriodHodgeSheaf.Underlying

@[expose] public section

/-!
# The shifted de Rham comparison on a smooth stratum
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

attribute [local instance] HasDerivedCategory.standard

variable (F)

/-- The comparison in the derived category using the perverse
shift on both the Betti sheaf and the analytic de Rham complex. -/
abbrev Realizes (B : Sheaves X) (d : ℤ) :=
  (shiftFunctor _ d).obj (DerivedCategory.Q.obj (placed 0 B)) ≅
    (shiftFunctor _ d).obj (DerivedCategory.Q.obj (complex F))

variable {d : ℤ} {B : Sheaves X}

def unshift (h : Realizes F B d) : Realization (complex F) 0 B :=
  (shiftFunctor (DerivedCategory (Sheaves X)) d).preimageIso h

def sheafIso (h : Realizes F B d) : B ≅ (HodgeSheaf.solutions F).sheaf :=
  (leading F).solutionsIso (unshift F h)

/-- On arbitrary Betti stalks, flat germs are local representatives. -/
def onStalks (h : Realizes F B d) : Comparison (Stalks.rule B).atPoint F :=
  (leading F).onStalks (unshift F h)

variable {V : Points X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {A : Rule V}

/-- When the sheaf is presented by a local system, the comparison
uses the given geometric fibers directly. -/
def comparison (a : A.System) (h : Realizes F A.sheaf d) : Comparison A.atPoint F :=
  (leading F).comparison a (unshift F h)

theorem comparison_germ (a : A.System) (h : Realizes F A.sheaf d)
    {U : Opens (Points X)} (s : A.sections U) {x} (hx : x ∈ U) :
    (comparison F a h).toDR x (s.val x) =
      (((sheafIso F h).hom.hom.app (op U)).hom s : (HodgeSheaf.solutions F).sections U).val x :=
  compare_image F a (sheafIso F h) s hx

end SharpPeriods.AnalyticDR
