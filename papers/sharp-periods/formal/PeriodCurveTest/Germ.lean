module

public import PeriodCurveTest.Selection
public import PeriodGeometry.FractionDerivation
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# One-variable holomorphic germs and the logarithmic derivative
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter HolomorphicGerm SharpLN.LN Horizontal

namespace DiscGerm

abbrev O := Hol 1
abbrev K := FractionRing O
abbrev X : O := coord 0

def line (t : ℂ) : Space 1 := fun _ => t

theorem line_zero : line 0 = 0 := rfl

theorem line_coord (z : Space 1) : line (z 0) = z := funext fun i => congrArg z (Subsingleton.elim _ i)

theorem analytic_line : AnalyticAt ℂ line 0 := AnalyticAt.pi (fun _ => analyticAt_id)

variable {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)

include hf in
theorem pull : AnalyticAt ℂ (fun z : Space 1 => f (z 0)) 0 :=
  hf.comp (f := fun z : Space 1 => z 0) (x := 0) (proj_analytic _ _)

def ofAnalytic : O := germ (pull hf)

theorem of_eq : ofAnalytic hf = ofAnalytic hg ↔ f =ᶠ[𝓝 0] g := by
  rw [ofAnalytic,ofAnalytic,germ_eq]
  have h : Tendsto line (𝓝 0) (𝓝 0) := analytic_line.continuousAt
  have t : Tendsto (fun z : Space 1 => z 0) (𝓝 0) (𝓝 0) := (proj_analytic 0 0).continuousAt
  exact ⟨fun e => h.eventually e,fun e => t.eventually e⟩

def eval (x : O) := rep x ∘ line

theorem eval_analytic (x : O) : AnalyticAt ℂ (eval x) 0 :=
  (analytic x).comp (f := line) (x := 0) analytic_line

theorem of_eval (x : O) : ofAnalytic (eval_analytic x) = x := by
  refine Eq.trans ?_ (germ_rep x)
  apply (germ_eq _ _).mpr
  exact Eventually.of_forall fun z => congrArg (rep x) (line_coord z)

theorem eval_origin (x : O) : eval x 0 = origin x := congrArg origin (of_eval x)

theorem of_add : ofAnalytic (hf.add hg) = ofAnalytic hf + ofAnalytic hg := rfl

theorem of_mul : ofAnalytic (hf.mul hg) = ofAnalytic hf * ofAnalytic hg := rfl

theorem of_pow (n : ℕ) : ofAnalytic (hf.pow n) = ofAnalytic hf ^ n := rfl

theorem of_ne (h : ofAnalytic hf ≠ 0) : ¬∀ᶠ z in 𝓝 0, f z = 0 :=
  fun e => h ((of_eq hf analyticAt_const).mpr e)

theorem eval_ne {x : O} (hx : x ≠ 0) : ∀ᶠ z in 𝓝[≠] 0, eval x z ≠ 0 :=
  (eval_analytic x).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (of_ne _ (by rw [of_eval]; exact hx))

theorem factor {x : O} (hx : x ≠ 0) : ∃ (n : ℕ) (u : Oˣ), x = u * X^n := by
  obtain ⟨n,f,hf,h0,he⟩ := (eval_analytic x).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (of_ne _ (by rw [of_eval]; exact hx))
  obtain ⟨u,hu⟩ := (unit_iff (ofAnalytic hf)).mpr h0
  refine ⟨n,u,?_⟩
  rw [hu,mul_comm,← of_eval x]
  have hi : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  rw [show X = ofAnalytic hi from rfl,← of_pow,← of_mul,of_eq]
  exact he.mono fun _ hz => by simpa only [Pi.mul_apply,Pi.pow_apply,sub_zero,smul_eq_mul] using hz

theorem of_deriv : (derivative 0).op (ofAnalytic hf) = ofAnalytic hf.deriv := by
  change partialValue 0 (germ (pull hf)) = _
  rw [partial_germ]
  apply (germ_eq _ _).mpr
  have t : Tendsto (fun z : Space 1 => z 0) (𝓝 0) (𝓝 0) := (proj_analytic 0 0).continuousAt
  filter_upwards [(pull hf).eventually_analyticAt,t.eventually hf.eventually_analyticAt] with z hz h
  apply direction_eq_of_slice hz.differentiableAt
  simpa only [Function.update_self] using h.differentiableAt.hasDerivAt

theorem diff_X : (derivative 0).op X = 1 := (derivative_coord _ _).trans (ite_eq_left rfl)

theorem prime : Irreducible X := by
  refine ⟨fun h => (h.map origin).ne_zero rfl,fun {a b} he => ?_⟩
  by_contra! h
  have ha : origin a = 0 := not_ne_iff.mp ((unit_iff a).not.mp h.1)
  have hb : origin b = 0 := not_ne_iff.mp ((unit_iff b).not.mp h.2)
  have hm := congrArg (fun x : O => origin ((derivative 0).op x)) he
  rw [diff_X,map_one,(derivative 0).product,map_add,map_mul,map_mul,ha,hb,zero_mul,mul_zero,zero_add] at hm
  exact one_ne_zero hm

scoped instance : IsDiscreteValuationRing O :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨X,prime,fun hx => by
    obtain ⟨n,u,hu⟩ := factor hx
    exact ⟨n,u,(mul_comm ..).trans hu.symm⟩⟩

end DiscGerm

end SharpPeriods.CurveTest
