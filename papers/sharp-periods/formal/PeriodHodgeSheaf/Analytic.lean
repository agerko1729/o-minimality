module

public import PeriodHodgeSheaf.Gluing
public import PeriodHodgeComparison.Closed

@[expose] public section

/-!
# Sheaves of analytic sections and the covariant derivative
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

open AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M)

abbrev Points (X : Schemes.Space) := TopCat.of (Schemes.Point X)

abbrev Sheaves (X : Schemes.Space) := TopCat.Sheaf (ModuleCat.{0} ℂ) (Points X)

/-- Analytic sections of the associated holomorphic vector bundle,
tested in local flat frames on holomorphic chart probes. -/
def analytic : Rule (X := Points X) (Fibre M) where
  atPoint x := {
    carrier := {s | Holomorphic F x s}
    zero_mem' := fun _ => analyticAt_const
    add_mem' := fun hs ht a => (hs a).add (ht a)
    smul_mem' := fun _ _ hs a => analyticAt_const.mul (hs a) }
  congr h e a := (h a).congr (a.germ e)

/-- The field of evaluations of a one-form on all probe tangents
against all local horizontal duals. -/
abbrev TestValue (x : Schemes.Point X) :=
  (a : TangentProbe F x) → (Hodge.Vec a.n →L[ℂ] ℂ)

def tests : Rule (X := Points X) (TestValue F) where
  atPoint _ := ⊤
  congr _ _ := Submodule.mem_top

def solutions : Rule (X := Points X) (Fibre M) where
  atPoint := HodgeComparison.kernel F
  congr h e := kernel_congr h e

variable (U : Opens (Points X))

def evaluateD (s : (analytic F).sections U) : (tests F).sections U :=
  ⟨Rule.cut U (fun _ a => a.covariant s.val), (tests F).cut_mem U (fun _ _ => Submodule.mem_top)⟩

theorem evaluateD_eq (s : (analytic F).sections U) {x} (hx : x ∈ U) (a : TangentProbe F x) :
    (evaluateD F U s).val x a = a.covariant s.val :=
  congrFun (Rule.cut_eq (V := TestValue F) U hx (fun _ b => b.covariant s.val)) a

def differential : (analytic F).sections U →ₗ[ℂ] (tests F).sections U where
  toFun := evaluateD F U
  map_add' s t := by
    apply Rule.ext
    intro x hx
    funext a
    change (evaluateD F U (s+t)).val x a = (evaluateD F U s).val x a + (evaluateD F U t).val x a
    rw [evaluateD_eq _ _ _ hx, evaluateD_eq _ _ _ hx, evaluateD_eq _ _ _ hx]
    exact fderiv_add (s.property.1 x hx a).differentiableAt (t.property.1 x hx a).differentiableAt
  map_smul' c s := by
    apply Rule.ext
    intro x hx
    funext a
    change (evaluateD F U (c • s)).val x a = c • (evaluateD F U s).val x a
    rw [evaluateD_eq _ _ _ hx, evaluateD_eq _ _ _ hx]
    exact fderiv_const_smul (s.property.1 x hx a).differentiableAt c

theorem differential_eq (s : (analytic F).sections U) {x} (hx : x ∈ U) (a : TangentProbe F x) :
    (differential F U s).val x a = a.covariant s.val := evaluateD_eq F U s hx a

theorem differential_res {W : Opens (Points X)} (h : W ≤ U) (s : (analytic F).sections U) :
    differential F W ((analytic F).res h s) = (tests F).res h (differential F U s) := by
  apply Rule.ext
  intro x hx
  rw [Rule.res_eq _ _ _ hx]
  funext a
  rw [differential_eq _ _ _ hx, differential_eq _ _ _ (h hx)]
  exact (a.germ (Rule.cut_near W hx s.val)).fderiv_eq

end SharpPeriods.HodgeSheaf
