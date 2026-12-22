module

public import Speissegger.Answer.Quadratic
public import Mathlib.Analysis.SpecialFunctions.CompareExp

/-!
# The ordinary little-o formulation on a standard quadratic domain

Any finite initial list of truncation estimates may be omitted.
In particular it makes no difference whether the index starts at
zero or one in the course definition.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Question

open Asymptotics
set_option autoImplicit false

def towards (C : ℝ) := comap Complex.re atTop ⊓ 𝓟 (quadratic C)

lemma towards_test {C : ℝ} {P : ℂ → Prop} :
    (∀ᶠ z in towards C, P z) ↔ ∃ R : ℝ, ∀ z ∈ quadratic C, R ≤ z.re → P z := by
  rw [towards,eventually_inf_principal,eventually_comap,eventually_atTop]
  exact ⟨fun ⟨R,h⟩ => ⟨R,fun z hz hv => h z.re hv z rfl hz⟩,
    fun ⟨R,h⟩ => ⟨R,fun _ hv z he hz => h z hz (he.symm ▸ hv)⟩⟩

lemma quadratic_im {C : ℝ} (hC : 0 < C) {z : ℂ} (hz : z ∈ quadratic C) (hr : 1 ≤ z.re) :
    |z.im| ≤ (2/C^2+1)*z.re^2 := by
  rw [quadratic_eq] at hz
  obtain ⟨w,a,hw,ha,he,hz⟩ := hz
  have hai : |a.im| ≤ a.re := by
    have hh := congrArg Complex.re he
    simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.one_re] at hh
    exact (sq_le_sq₀ (abs_nonneg _) ha.le).mp (by rw [sq_abs]; nlinarith)
  have hre : C*a.re ≤ z.re := by
    rw [hz]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith
  have him : z.im = (2*a.re+C)*a.im := by
    have hh := congrArg Complex.im he
    rw [hz]
    simp only [pow_two,Complex.mul_im,Complex.add_im,Complex.one_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,zero_add] at hh ⊢
    linarith
  have ha' : a.re ≤ z.re/C := (le_div_iff₀ hC).mpr (by rwa [mul_comm])
  calc
    |z.im| = (2*a.re+C)*|a.im| := by rw [him,abs_mul,abs_of_pos (by positivity)]
    _ ≤ (2*a.re+C)*a.re := mul_le_mul_of_nonneg_left hai (by positivity)
    _ = 2 * a.re^2 + C*a.re := by ring
    _ ≤ 2 * (z.re/C)^2 + z.re := by gcongr
    _ ≤ 2 * (z.re/C)^2 + z.re^2 := by nlinarith
    _ = (2/C^2+1)*z.re^2 := by ring

lemma towards_exponential {C : ℝ} (hC : 0 < C) : Complex.IsExpCmpFilter (towards C) := by
  have hr : Tendsto Complex.re (towards C) atTop := (tendsto_comap.mono_left inf_le_left)
  apply Complex.IsExpCmpFilter.of_isBigO_im_re_pow hr 2
  refine Asymptotics.IsBigO.of_bound (2/C^2+1) (towards_test.mpr ⟨1,?_⟩)
  intro z hz hv
  simpa only [Real.norm_eq_abs,abs_sq] using quadratic_im hC hz hv

lemma polynomial_small {C b d : ℝ} (hC : 0 < C) (hd : b < d) (p : Polynomial ℂ) :
    (fun z : ℂ => p.eval z * Complex.exp (b*z)) =o[towards C] (fun z => Complex.exp (d*z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add,add_mul] using hp.add hq
  | monomial n c =>
    have h := ((towards_exponential hC).isLittleO_pow_mul_exp hd n 0).const_mul_left c
    simpa only [Polynomial.eval_monomial,mul_assoc,pow_zero,one_mul] using h

def remainder (s : DulacSeries) (G : ℂ → ℂ) (j : ℕ) (z : ℂ) := G z - s.partialSum j z

def weight (s : DulacSeries) (j : ℕ) (z : ℂ) := Complex.exp ((-s.exponent j : ℝ)*z)

lemma weight_norm (s : DulacSeries) (j : ℕ) (z : ℂ) :
    ‖weight s j z‖ = Real.exp (-s.exponent j * z.re) := by
  simp [weight,Complex.norm_exp,Complex.mul_re]

lemma shorter {C : ℝ} {s : DulacSeries} {G : ℂ → ℂ} {j : ℕ} (hC : 0 < C)
    (hh : remainder s G (j+1) =o[towards C] weight s (j+1)) :
    remainder s G j =o[towards C] weight s j := by
  have hl := neg_lt_neg (s.increasing (Nat.lt_succ_self j))
  have hw : weight s (j+1) =o[towards C] weight s j := by
    unfold weight
    simpa only [Polynomial.eval_one,one_mul] using polynomial_small hC hl 1
  have ht := polynomial_small hC hl ((s.polynomial (j+1)).map (algebraMap ℝ ℂ))
  have h := (hh.trans hw).add ht
  convert h using 1
  funext z
  simp only [remainder,DulacSeries.partialSum,Finset.sum_range_succ,Polynomial.eval_map]
  ring

theorem expansion_of_littleO {s : DulacSeries} {f : ℝ → ℝ} {C : ℝ} {G : ℂ → ℂ}
    (hC : 0 < C) (hG : DifferentiableOn ℂ G (quadratic C))
    (hr : ∀ᶠ t : ℝ in atTop, G t = (f (Real.exp (-t)) : ℂ))
    (he : ∀ᶠ n in atTop,
      (fun z => G z - s.partialSum n z) =o[towards C] (fun z => Real.exp (-s.exponent n*z.re))) :
    Expansion f C G s := by
  refine ⟨hC,hG,hr,fun n ε hε => ?_⟩
  obtain ⟨N,hN,hn⟩ := (he.and (eventually_ge_atTop n)).exists
  have hx : remainder s G N =o[towards C] weight s N := by
    refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [hN.bound hc] with z hz
    simpa only [remainder,weight_norm,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hz
  have hy : remainder s G n =o[towards C] weight s n := by
    induction hn using Nat.decreasingInduction with
    | self => exact hx
    | of_succ j _ ih => exact shorter hC ih
  apply towards_test.mp
  filter_upwards [hy.bound hε] with z hz
  rwa [weight_norm] at hz

end Speissegger.Question
