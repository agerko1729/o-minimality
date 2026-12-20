module

public import PeriodSchmidScale.Action

@[expose] public section

/-!
# Rapid approximation of a flag and the rescaled exponential
-/

noncomputable section

namespace SharpPeriods.SchmidScale

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
variable (d : Fin r → ℤ) (t : ℝ) (N Q : Mat r)


def Fast (x : ℝ → Vec r) (v : Vec r) :=
  ∀ a : ℤ,Tendsto (fun t : ℝ => ((t^a:ℝ):ℂ) • (x t-v)) atTop (𝓝 0)

theorem vector_limit {k : ℤ} {x : ℝ → Vec r} {v : Vec r}
    (h : Fast x v) (m : v∈weight d k) :
    Tendsto (fun t : ℝ => ((t^(-k):ℝ):ℂ) • (dilation d t *ᵥ x t)) atTop (𝓝 (head d k *ᵥ v)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have q := tendsto_pi_nhds.mp (h (d i-k)) i
  have p : Tendsto (fun t : ℝ => ((t^(d i-k):ℝ):ℂ)*v i) atTop (𝓝 ((head d k *ᵥ v) i)) := by
    by_cases s : k<d i
    · simp [m i s,head_apply]
    simpa only [sub_eq_zero,ite_mul,one_mul,zero_mul,head_apply] using
      (power_limit (k := d i-k) (by omega)).mul_const (v i)
  have u := q.add p
  simp only [Pi.zero_apply,zero_add] at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,dilation,mulVec_diagonal]
  rw [sub_eq_add_neg (d i),zpow_add₀ hw.ne',Complex.ofReal_mul]
  ring

theorem eval_limit {l : Filter ℝ} {A : ℝ → Mat r} {B : Mat r} {x : ℝ → Vec r} {v : Vec r}
    (a : Tendsto A l (𝓝 B)) (b : Tendsto x l (𝓝 v)) :
    Tendsto (fun t => A t *ᵥ x t) l (𝓝 (B *ᵥ v)) :=
  ((continuous_fst.matrix_mulVec continuous_snd).tendsto (B,v)).comp (a.prodMk_nhds b)

def travel (b : ℂ) := exp (((t:ℂ)^2+b) • N)

theorem travel_limit {k : ℤ} {x : ℝ → Vec r} {v : Vec r} (a : drops d N) (b : ℂ)
    (h : Fast x v) (m : v∈weight d k) :
    Tendsto (fun t : ℝ => ((t^(-k):ℝ):ℂ) • (dilation d t *ᵥ (travel t N b *ᵥ x t)))
      atTop (𝓝 (exp (initial d N) *ᵥ (head d k *ᵥ v))) := by
  let f := fun t : ℝ => 1+b*((t^(-2:ℤ):ℝ):ℂ)
  have u : Tendsto f atTop (𝓝 1) := by
    simpa [f] using ((power_limit (k := -2) (by omega)).const_mul b).const_add 1
  have w := u.smul (converges d N a)
  rw [one_smul] at w
  have e := (NormedSpace.exp_continuous.tendsto (initial d N)).comp w
  refine (eval_limit e (vector_limit d h m)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have j : f z * (z:ℂ)^2=(z:ℂ)^2+b := by
    have n : (z:ℂ)≠0 := by exact_mod_cast hz.ne'
    unfold f
    push_cast
    rw [_root_.zpow_neg,zpow_two]
    field_simp
  have p : SemiconjBy (dilation d z) (((z:ℂ)^2+b) • N) (f z • speed d z N) := by
    unfold SemiconjBy
    rw [← j,mul_smul,mul_smul_comm,smul_mul_assoc,(conjugates d z N hz.ne').eq]
  simp only [Function.comp_apply,travel,mulVec_smul,mulVec_mulVec]
  exact congrArg (fun A : Mat r => ((z^(-k):ℝ):ℂ) • (A *ᵥ x z)) p.exp_right.eq.symm


end SharpPeriods.SchmidScale
