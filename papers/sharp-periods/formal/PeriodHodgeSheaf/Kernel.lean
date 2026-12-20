module

public import PeriodHodgeSheaf.Operator

@[expose] public section

/-!
# Horizontal sections are the categorical kernel of the connection
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

open AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M)


variable {F} {A : Sheaves X}

theorem inclusion_mono {f g : A ⟶ (solutions F).sheaf} (e : f ≫ inclusion F = g ≫ inclusion F) :
    f = g := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have k := ConcreteCategory.congr_hom
    (congrArg (fun φ : A ⟶ (analytic F).sheaf => φ.hom.app U) e) x
  exact Subtype.ext (congrArg (fun a : (analytic F).sections U.unop => a.val) k)

instance : Mono (inclusion F) := ⟨fun _ _ e => inclusion_mono e⟩

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
variable (g : A ⟶ (analytic F).sheaf) (hg : g ≫ nabla F = 0)

include hg in
theorem lift_mem (U : (Opens (Points X))ᵒᵖ) (s : A.obj.obj U) :
    ((g.hom.app U).hom s : (analytic F).sections U.unop).val ∈ (solutions F).sections U.unop := by
  apply horizontal
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ : A ⟶ (tests F).sheaf => φ.hom.app U) hg) s

def liftSection (U : (Opens (Points X))ᵒᵖ) : A.obj.obj U →ₗ[ℂ] (solutions F).sections U.unop :=
  LinearMap.codRestrict _ (((analytic F).sections U.unop).subtype.comp (g.hom.app U).hom)
    (lift_mem g hg U)

def lift : A ⟶ (solutions F).sheaf := ObjectProperty.homMk {
  app U := ModuleCat.ofHom (liftSection g hg U)
  naturality U W i := by
    refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
    have k := ConcreteCategory.congr_hom (g.hom.naturality i) s
    exact Subtype.ext (congrArg (fun a : (analytic F).sections W.unop => a.val) k) }

theorem lift_fac : lift g hg ≫ inclusion F = g := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable (F)

/-- This uses constancy on smooth chart balls to prove the
universal property among all sheaves of complex vector spaces. -/
def isKernel : IsLimit (KernelFork.ofι (inclusion F) (sequence F)) :=
  KernelFork.IsLimit.ofι' (inclusion F) (sequence F) fun g h => ⟨lift g h, lift_fac g h⟩

end SharpPeriods.HodgeSheaf
