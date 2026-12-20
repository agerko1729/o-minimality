module

public import PeriodAnalyticDR.Zero

@[expose] public section

/-!
# The one-form evaluation and the covariant derivative
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable (F) (U : Opens (Points X))

def probeValues : Forms F 1 →ₗ[ℂ] ((x : Points X) → TestValue F x) where
  toFun s x a := (single a.n).symm (s x a)
  map_add' s t := funext fun x => funext fun a => map_add (single a.n).symm (s x a) (t x a)
  map_smul' c s := funext fun x => funext fun a => map_smul (single a.n).symm c (s x a)

def one : (omega F 1).sections U →ₗ[ℂ] (tests F).sections U :=
  (probeValues F).restrict fun s h => ⟨fun _ _ => Submodule.mem_top, fun x hx => by
    funext a
    change (single a.n).symm (s x a) = 0
    rw [h.2 _ hx, Pi.zero_apply, map_zero]⟩

theorem one_res {W : Opens (Points X)} (h : W ≤ U) (s : (omega F 1).sections U) :
    one F W ((omega F 1).res h s) = (tests F).res h (one F U s) := by
  apply Rule.ext
  intro x hx
  rw [Rule.res_eq _ _ _ hx]
  funext a
  exact congrArg (single a.n).symm (congrFun ((omega F 1).res_eq h s hx) a)

def evaluate : Ω F 1 ⟶ (tests F).sheaf := Rule.map (one F) (one_res F _)

theorem one_injective : Function.Injective (one F U) := by
  intro s t he
  apply Rule.ext
  intro x _
  funext a
  exact (single a.n).symm.injective (congrArg (fun v : (tests F).sections U => v.val x a) he)

instance : Mono (evaluate F) where
  right_cancellation f g h := by
    refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply one_injective F U.unop
    exact ConcreteCategory.congr_hom
      (congrArg (fun m : _ ⟶ (tests F).sheaf => m.hom.app U) h) s

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem first_section (s : (analytic F).sections U) :
    one F U (dLocal F 0 U (scalarOn F U s)) = differential F U s := by
  apply Rule.ext
  intro x hx
  funext a
  change (single a.n).symm ((dLocal F 0 U (scalarOn F U s)).val x a) = _
  rw [dLocal_eq _ _ _ _ hx, differential_eq _ _ _ hx]
  exact (congrArg (single a.n).symm (first s.val a)).trans ((single a.n).symm_apply_apply _)

/-- The first analytic differential is precisely the connection,
tested on the tangent vectors of all smooth charts. -/
theorem comm : (scalarIso F).hom ≫ d F 0 ≫ evaluate F = nabla F := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  exact ModuleCat.hom_ext (LinearMap.ext (first_section F U.unop))

end SharpPeriods.AnalyticDR
