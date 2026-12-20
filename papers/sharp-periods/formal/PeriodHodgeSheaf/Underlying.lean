module

public import PeriodHodgeSheaf.Derived
public import PeriodHodgeSheaf.Represented

@[expose] public section

/-!
# Comparison on the stalks of the underlying Betti sheaf
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

open AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M)

variable (K : CochainComplex (Sheaves X) ℤ) (i : ℤ)
variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

variable {F K i} (L : Leading F K i) {B : Sheaves X}

/-- There is no local frame hypothesis on the Betti side. Its
fibers are categorical stalks and its germs are represented by
actual sections near each point. -/
def Leading.onStalks (e : Realization K i B) : Comparison (Stalks.rule B).atPoint F :=
  compare F (Stalks.system B) ((asIso (Stalks.canonical B)).symm ≪≫ L.solutionsIso e)

/-- On any representative the fiber map is restriction of the
map on cohomology sheaves. -/
theorem Leading.onStalks_germ (e : Realization K i B)
    {U : Opens (Points X)} (s : B.presheaf.obj (op U)) {x} (hx : x ∈ U) :
    (L.onStalks e).toDR x ((B.presheaf.germ U x hx).hom s) =
      (((L.solutionsIso e).hom.hom.app (op U)).hom s : (solutions F).sections U).val x := by
  let p := (asIso (Stalks.canonical B)).symm ≪≫ L.solutionsIso e
  have k := compare_image F (Stalks.system B) p (Stalks.toSection B U s) hx
  have he : Stalks.canonical B ≫ p.hom = (L.solutionsIso e).hom :=
    (asIso (Stalks.canonical B)).hom_inv_id_assoc _
  have hv := ConcreteCategory.congr_hom
    (congrArg (fun f : B ⟶ (solutions F).sheaf => f.hom.app (op U)) he) s
  rw [← Stalks.field_eq B s hx]
  exact k.trans (congrArg (fun u : (solutions F).sections U => u.val x) hv)

end SharpPeriods.HodgeSheaf
