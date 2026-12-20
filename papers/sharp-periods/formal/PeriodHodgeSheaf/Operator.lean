module

public import PeriodHodgeSheaf.Analytic
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

/-!
# The first differential of the analytic de Rham complex
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

namespace Rule

variable {X : TopCat.{0}} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
variable {A : Rule V} {B : Rule W}

def map (φ : ∀ U, A.sections U →ₗ[ℂ] B.sections U)
    (h : ∀ {U W} (i : W ≤ U) u, φ W (A.res i u) = B.res i (φ U u)) :
    A.sheaf ⟶ B.sheaf :=
  ObjectProperty.homMk {
    app U := ModuleCat.ofHom (φ U.unop)
    naturality _ _ i := ModuleCat.hom_ext (LinearMap.ext fun u => h (leOfHom i.unop) u) }

end Rule

open AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M)


def nabla : (analytic F).sheaf ⟶ (tests F).sheaf :=
  Rule.map (differential F) (differential_res F _)

variable (U : Opens (Points X))

def includeSections : (solutions F).sections U →ₗ[ℂ] (analytic F).sections U :=
  Submodule.inclusion (fun _ h => ⟨fun x hx => (closed_of_kernel F (h.1 x hx)).1, h.2⟩)

def inclusion : (solutions F).sheaf ⟶ (analytic F).sheaf :=
  Rule.map (includeSections F) (fun _ _ => rfl)

theorem annihilates (s : (solutions F).sections U) :
    differential F U (includeSections F U s) = 0 := by
  apply Rule.ext
  intro x hx
  funext a
  rw [differential_eq _ _ _ hx]
  exact (closed_of_kernel F (s.property.1 x hx)).2 a

theorem sequence : inclusion F ≫ nabla F = 0 := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  exact ModuleCat.hom_ext (LinearMap.ext (annihilates F U.unop))

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem horizontal (s : (analytic F).sections U) (h : differential F U s = 0) :
    s.val ∈ (solutions F).sections U := by
  refine ⟨fun x hx => kernel_of_closed ?_, s.property.2⟩
  filter_upwards [U.2.mem_nhds hx] with y hy
  refine ⟨s.property.1 _ hy, fun a => ?_⟩
  rw [← differential_eq F U s hy a, h]
  rfl

end SharpPeriods.HodgeSheaf
