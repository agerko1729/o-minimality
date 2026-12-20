module

public import PeriodHodgeSheaf.Isomorphism
public import PeriodHodgeSheaf.Analytic
public import PeriodHodgeComparison.Pairing

@[expose] public section

/-!
# Comparison with the local system of the connection
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

open AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M)

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem solutions_system : (solutions F).System :=
  ⟨kernel_near, kernel_unique, kernel_onto F⟩

variable {V : Points X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {A : Rule V}

/-- An isomorphism of sheaves suffices for comparison on the actual
fibers, flat cohomology germs and their dual cycles. -/
def compare (a : A.System) (e : A.sheaf ≅ (solutions F).sheaf) :
    Comparison A.atPoint F :=
  ⟨a.onFiber (solutions_system F) e, a.flat (solutions_system F) e⟩

theorem compare_image (a : A.System) (e : A.sheaf ≅ (solutions F).sheaf)
    {U : Opens (Points X)} (u : A.sections U) {x} (hx : x ∈ U) :
    (compare F a e).toDR x (u.val x) =
      ((e.hom.hom.app (op U)).hom u : (solutions F).sections U).val x :=
  a.image (solutions_system F) e u hx

end SharpPeriods.HodgeSheaf
