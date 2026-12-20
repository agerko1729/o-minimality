module

public import PeriodAnalyticDR.Frame
public import PeriodAnalyticDR.Recovery
public import PeriodAnalyticDR.Sequence

@[expose] public section

/-!
# The sheaf of holomorphic sections is the sheaf of zero-forms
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

variable (F) (U : Opens (Points X))

theorem scalar_mem (s : Field M) (h : s ∈ (analytic F).sections U) :
    sectionForm F s ∈ (omega F 0).sections U :=
  ⟨fun x hx => coordinates s ((U.2.eventually_mem hx).mono fun y hy => h.1 y hy),
    fun x hx => by
      change scalar F x (s x) = 0
      rw [h.2 _ hx, map_zero]⟩

def scalarOn : (analytic F).sections U →ₗ[ℂ] (omega F 0).sections U :=
  (sectionForm F).restrict (scalar_mem F U)

theorem scalar_bijective : Function.Bijective (scalarOn F U) := by
  constructor
  · intro s t e
    exact Rule.ext _ (fun x _ => scalar_injective F x (congrArg
      (fun z : (omega F 0).sections U => z.val x) e))
  · intro t
    obtain ⟨s, hs⟩ := recover t
    exact ⟨s, Subtype.ext hs⟩

theorem scalar_res {W : Opens (Points X)} (h : W ≤ U) (s : (analytic F).sections U) :
    scalarOn F W ((analytic F).res h s) = (omega F 0).res h (scalarOn F U s) := by
  apply Rule.ext
  intro x hx
  rw [Rule.res_eq _ _ _ hx]
  exact congrArg (scalar F x) ((analytic F).res_eq h s hx)

def scalarComponent : (analytic F).presheaf.obj (op U) ≅ (omega F 0).presheaf.obj (op U) :=
  (LinearEquiv.ofBijective (scalarOn F U) (scalar_bijective F U)).toModuleIso

/-- The degree zero identification is a sheaf isomorphism,
natural under restriction to every open set. -/
def scalarIso : (analytic F).sheaf ≅ Ω F 0 :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U => scalarComponent F U.unop)
    (fun i => ModuleCat.hom_ext (LinearMap.ext (scalar_res F _ (leOfHom i.unop)))))

end SharpPeriods.AnalyticDR
