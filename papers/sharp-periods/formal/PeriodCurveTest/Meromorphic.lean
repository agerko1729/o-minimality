module

public import PeriodCurveTest.Germ
public import Mathlib.Analysis.Meromorphic.Basic

@[expose] public section

/-!
# Reading the fraction field of holomorphic germs on punctured discs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter HolomorphicGerm

namespace DiscGerm

abbrev Punct := Germ (𝓝[≠] (0:ℂ)) ℂ

def trace : (ℂ → ℂ) →+* Punct := Germ.coeRingHom _

theorem trace_eq {f g : ℂ → ℂ} : trace f = trace g ↔ f =ᶠ[𝓝[≠] 0] g := Germ.coe_eq

theorem eval_agrees {x : O} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ofAnalytic hf = x) :
    trace (eval x) = trace f :=
  trace_eq.mpr (((of_eq _ _).mp ((of_eval x).trans h.symm)).filter_mono nhdsWithin_le_nhds)

def restrict : O →+* Punct where
  toFun x := trace (eval x)
  map_zero' := eval_agrees (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) 0) rfl
  map_one' := eval_agrees (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0) rfl
  map_add' a b := eval_agrees ((eval_analytic a).add (eval_analytic b)) (by rw [of_add (eval_analytic a) (eval_analytic b),of_eval,of_eval])
  map_mul' a b := eval_agrees ((eval_analytic a).mul (eval_analytic b)) (by rw [of_mul (eval_analytic a) (eval_analytic b),of_eval,of_eval])

theorem nonzero_unit (x : nonZeroDivisors O) : IsUnit (restrict x) := by
  refine isUnit_iff_exists_inv.mpr ⟨trace (eval x)⁻¹,?_⟩
  apply Germ.coe_eq.mpr
  exact (eval_ne (nonZeroDivisors.ne_zero x.property)).mono fun _ h => mul_inv_cancel₀ h

def read : K →+* Punct := IsLocalization.lift nonzero_unit

abbrev inc : O →+* K := algebraMap O K

def Rep (x : K) (f : ℂ → ℂ) : Prop := read x = trace f

namespace Rep

variable {x y : K} {f g : ℂ → ℂ}

theorem zero : Rep 0 (fun _ => 0) := map_zero read

theorem one : Rep 1 (fun _ => 1) := map_one read

theorem regular (x : O) : Rep (inc x) (eval x) := IsLocalization.lift_eq nonzero_unit x

theorem analytic (h : AnalyticAt ℂ f 0) : Rep (inc (ofAnalytic h)) f :=
  (regular _).trans (eval_agrees h rfl)

theorem const (z : ℂ) : Rep (inc (constant z)) (fun _ => z) := analytic analyticAt_const

theorem parameter : Rep (inc X) (fun z => z) := analytic analyticAt_id

theorem congr (h : Rep x f) (he : f =ᶠ[𝓝[≠] 0] g) : Rep x g := h.trans (trace_eq.mpr he)

theorem eq (h : Rep x f) (h' : Rep y g) (he : x = y) : f =ᶠ[𝓝[≠] 0] g :=
  trace_eq.mp (h.symm.trans ((congrArg read he).trans h'))

theorem add (h : Rep x f) (h' : Rep y g) : Rep (x+y) (fun z => f z + g z) := by
  change read (x+y) = trace (f+g)
  rw [map_add,map_add,h,h']

theorem mul (h : Rep x f) (h' : Rep y g) : Rep (x*y) (fun z => f z * g z) := by
  change read (x*y) = trace (f*g)
  rw [map_mul,map_mul,h,h']

theorem pow (h : Rep x f) (n : ℕ) : Rep (x^n) (fun z => f z ^ n) := by
  change read (x^n) = trace (f^n)
  rw [map_pow,map_pow,h]

theorem sum {α : Type*} (s : Finset α) {x : α → K} {f : α → ℂ → ℂ}
    (h : ∀ i ∈ s, Rep (x i) (f i)) : Rep (∑ i ∈ s, x i) (fun z => ∑ i ∈ s, f i z) := by
  rw [show (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i from funext fun _ => (Finset.sum_apply ..).symm]
  rw [Rep,map_sum,map_sum]
  exact Finset.sum_congr rfl h

theorem ne (h : Rep x f) (hx : x ≠ 0) : ∀ᶠ z in 𝓝[≠] 0, f z ≠ 0 := by
  have ht := (isUnit_iff_ne_zero.mpr hx).map read
  rw [h] at ht
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp ht
  induction g using Germ.inductionOn with
  | h g =>
    change trace f * trace g = 1 at hg
    rw [← map_mul,← map_one trace,trace_eq] at hg
    exact hg.mono fun _ he => left_ne_zero_of_mul (he.trans_ne one_ne_zero)

theorem div (h : Rep x f) (h' : Rep y g) (hy : y ≠ 0) : Rep (x/y) (f/g) := by
  apply ((isUnit_iff_ne_zero.mpr hy).map read).mul_right_cancel
  rw [← map_mul,div_mul_cancel₀ _ hy,h,h',← map_mul,trace_eq]
  exact (h'.ne hy).mono fun _ he => (div_mul_cancel₀ _ he).symm

end Rep

theorem represents (x : K) : ∃ f, Rep x f ∧ MeromorphicAt f 0 := by
  obtain ⟨a,b,hb,he⟩ := RingDerivative.pair x
  rw [(eq_div_iff hb).mpr he]
  exact ⟨_,(Rep.regular a).div (Rep.regular b) hb,
    (eval_analytic a).meromorphicAt.div (eval_analytic b).meromorphicAt⟩

def fn (x : K) := (represents x).choose

theorem fn_rep (x : K) : Rep x (fn x) := (represents x).choose_spec.1

theorem Rep.meromorphic {x : K} {f : ℂ → ℂ} (h : Rep x f) : MeromorphicAt f 0 :=
  (represents x).choose_spec.2.congr ((fn_rep x).eq h rfl)

end DiscGerm

end SharpPeriods.CurveTest
