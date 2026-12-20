module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PeriodAdmissibleLog.Inverse
public import PeriodCurveTest.Gauge
public import PeriodGeometry.Energy
public import PeriodHodge.Gauge

@[expose] public section

/-!
# Meromorphy from a bounded logarithmic equation
-/

namespace SharpPeriods.BoundaryDisc

open Set Function Filter Topology Matrix Exponential

set_option autoImplicit false

noncomputable section

/-!
## The unique logarithm with nilpotent residue
-/

section d2exp

open scoped Classical Topology Matrix.Norms.Operator
variable {r : ℕ} (B : Mat r)
def power (w : ℂ) := NormedSpace.exp (w • B)
theorem power_add (w v : ℂ) : power B (w+v) = power B w * power B v := by
  rw [power,add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)]
  rfl
@[simp] theorem power_zero : power B 0 = 1 := by rw [power,zero_smul,NormedSpace.exp_zero]
@[simp] theorem power_neg (w : ℂ) : power B (-w) * power B w = 1 := by rw [←power_add,neg_add_cancel,power_zero]
@[simp] theorem neg_power (w : ℂ) : power B w * power B (-w) = 1 := by rw [←power_add,add_neg_cancel,power_zero]
theorem unit (w : ℂ) : IsUnit (power B w) := isUnit_of_mul_isUnit_left ((neg_power B w).symm ▸ isUnit_one)
theorem commutes (w : ℂ) : Commute B (power B w) := ((Commute.refl B).smul_right w).exp_right

theorem finite_exp {n : ℕ} (h : B^n=0) : NormedSpace.exp B = IsNilpotent.exp B := by
  rw [IsNilpotent.exp_eq_sum h]
  have he := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) B
  have hs : NormedSpace.exp B = ∑j∈Finset.range n,(j.factorial : ℂ)⁻¹ • B^j :=
    he.unique (hasSum_sum_of_ne_finset_zero fun j hj => by
      rw [pow_eq_zero_of_le (by simpa using hj) h,smul_zero])
  rw [hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←IsScalarTower.algebraMap_smul ℂ ((j.factorial:ℚ)⁻¹),map_inv₀,map_natCast]

def residue (n : ℕ) (T : Mat r) := turn⁻¹ • AdmissibleLog.log n (T-1)
def Logarithm (T : Mat r) := IsNilpotent B ∧ power B turn = T
variable {n : ℕ} {T : Mat r} (h : (T-1)^n=0)
include h
theorem nil : (residue n T)^n=0 := by rw [residue,smul_pow,AdmissibleLog.log_nil h,smul_zero]
theorem selected : Logarithm (residue n T) T := by
  refine ⟨⟨n,nil h⟩,?_⟩
  rw [power,residue,smul_smul,mul_inv_cancel₀ turn_ne_zero,one_smul,
    finite_exp _ (AdmissibleLog.log_nil h),AdmissibleLog.exp_log h,add_sub_cancel]
theorem unique (hb : Logarithm B T) : B = residue n T := by
  obtain ⟨⟨m,hm⟩,he⟩ := hb
  have hn : (turn • B)^m=0 := by rw [smul_pow,hm,smul_zero]
  rw [power,finite_exp _ hn] at he
  have ht : turn • B = AdmissibleLog.log n (T-1) :=
    (AdmissibleLog.unique h ⟨m,hn⟩).mp (he.trans (add_sub_cancel _ _).symm)
  rw [residue,←ht,smul_smul,inv_mul_cancel₀ turn_ne_zero,one_smul]

end d2exp

/-!
## Untwisting an actual fundamental solution on the logarithmic cover
-/

section d2fund

open scoped Classical Topology Matrix.Norms.Operator
variable {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (B : Mat r)
def untwist (w : ℂ) := F.Y w * power B (-w)
def frame (z : ℂ) := untwist F B (Complex.log z)

theorem derivative (w : ℂ) (i j : Fin r) :
    HasDerivAt (fun u => power B u i j) ((power B w * B) i j) w := by
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  exact L.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_exp_smul_const B w)

theorem equation {w : ℂ} (hw : w.re<c) (i j : Fin r) :
    HasDerivAt (fun u => untwist F B u i j) ((A (Complex.exp w) * untwist F B w - untwist F B w * B) i j) w := by
  unfold untwist
  rw [← mul_assoc,mul_assoc (F.Y w),Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
  change HasDerivAt (fun u => ∑k,F.Y u i k * power B (-u) k j) _ w
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (derivative B (-w) k j).comp w (hasDerivAt_id' w).neg
  simpa only [Function.comp_def,Pi.neg_apply,mul_one,mul_neg,sub_eq_add_neg] using (F.eqn w hw i k).fun_mul h

variable (e : power B turn = F.M)
include e
theorem periodic : Periodic (fun w => if w.re<c then untwist F B w else 0) turn := by
  intro w
  have ht : (w+turn).re = w.re := by simp [turn,Complex.mul_re]
  change (if (w+turn).re<c then _ else _) = _
  rw [ht]
  by_cases h : w.re<c
  · simp only [h,↓reduceIte,untwist,F.deck w h,←e,neg_add_rev,power_add,mul_assoc]
    rw [←mul_assoc (power B turn),neg_power,one_mul]
  simp [h]

theorem agrees {w v : ℂ} (hw : w.re<c) (hv : Complex.exp v = Complex.exp w) :
    untwist F B v = untwist F B w := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hv
  have hv' : v.re<c := by rw [hk];simpa [Complex.mul_re] using hw
  have hp := (periodic F B e).int_mul k w
  change v=w+k*turn at hk
  rw [←hk] at hp
  simpa only [hw,hv',↓reduceIte] using hp

theorem frame_exp {w : ℂ} (hw : w.re<c) : frame F B (Complex.exp w) = untwist F B w :=
  agrees F B e hw (Complex.exp_log (Complex.exp_ne_zero _))
theorem reconstruct {w : ℂ} (hw : w.re<c) :
    frame F B (Complex.exp w) * power B w = F.Y w := by
  rw [frame_exp _ _ e hw,untwist,mul_assoc,power_neg,mul_one]

end d2fund

/-!
## Single-valued logarithmic gauge on a punctured disc
-/

section d2disc

open scoped Classical Topology Matrix.Norms.Operator
variable {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (B : Mat r)
def puncture (c : ℝ) := {z : ℂ | z≠0 ∧ ‖z‖ < Real.exp c}
theorem opened : IsOpen (puncture c) := (isOpen_ne).inter (isOpen_lt continuous_norm continuous_const)
theorem near : puncture c ∈ 𝓝[≠] (0:ℂ) :=
  inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
    (by simp [Real.exp_pos])))
theorem real_log {z : ℂ} (h : z∈puncture c) : (Complex.log z).re < c := by
  rw [Complex.log_re]
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h.1)).mpr h.2

theorem invertible {z : ℂ} (h : z∈puncture c) : IsUnit (frame F B z) :=
  (F.unit _ (real_log h)).mul (unit _ _)

variable (e : power B turn = F.M)
include e
theorem frame_deriv {z : ℂ} (h : z∈puncture c) (i j : Fin r) :
    HasDerivAt (fun t => frame F B t i j) ((A z * frame F B z - frame F B z * B) i j / z) z := by
  let q := fun t : ℂ => Complex.log (t / z) + Complex.log z
  have eq : q z = Complex.log z := by simp [q,h.1]
  have hd : HasDerivAt q z⁻¹ z := by
    have hz : z/z∈Complex.slitPlane := by simp [h.1]
    simpa only [div_self h.1,div_one,one_div] using (((hasDerivAt_id' z).div_const z).clog hz).add_const (Complex.log z)
  have he : (fun t => frame F B t i j) =ᶠ[𝓝 z] fun t => untwist F B (q t) i j := by
    filter_upwards [opened.mem_nhds h] with t ht
    have he' : Complex.exp (q t) = Complex.exp (Complex.log t) := by
      rw [show q t = _ + _ from rfl,Complex.exp_add,Complex.exp_log (div_ne_zero ht.1 h.1),
        Complex.exp_log h.1,Complex.exp_log ht.1,div_mul_cancel₀ _ h.1]
    exact congrArg (fun M : Mat r => M i j) (agrees F B e (real_log ht) he').symm
  have hq := (equation F B (show (q z).re<c by rw [eq];exact real_log h) i j).comp z hd
  rw [eq,Complex.exp_log h.1] at hq
  exact hq.congr_of_eventuallyEq he
theorem analytic (i j : Fin r) : AnalyticOnNhd ℂ (fun z => frame F B z i j) (puncture c) := by
  intro z hz
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Filter.mem_of_superset (opened.mem_nhds hz) fun _ h => (frame_deriv F B e h i j).differentiableAt)

end d2disc

/-!
## A radial bound for the logarithmic gauge
-/

section d2shift

open scoped Classical Topology Matrix.Norms.Operator
variable {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (B : Mat r)

open Boxes
private def shift (N : ℕ) (w : ℂ) := Complex.exp (N*w) • untwist F B w

private theorem shift_deriv (N : ℕ) {w : ℂ} (hw : w.re<c) (i j : Fin r) :
    HasDerivAt (fun u => shift F B N u i j)
      ((A (Complex.exp w)*shift F B N w + ((N:ℂ) • shift F B N w - shift F B N w*B)) i j) w := by
  have d := (Complex.hasDerivAt_exp (N*w)).comp w ((hasDerivAt_id' w).const_mul (N:ℂ))
  have h := d.fun_mul (equation F B hw i j)
  simp only [shift,mul_smul_comm,smul_mul_assoc,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [Function.comp_def,mul_one,Matrix.sub_apply] at h
  convert h using 1
  ring

private theorem radial {d : ℝ} (hd : d ≤ c) {L N : ℕ}
    (hA : ∀ z∈puncture d, ∀ i j, ‖A z i j‖ ≤ L)
    (hB : ∀ i j, ‖B i j‖ ≤ L) (hN : r*L+r*L ≤ N)
    (w : ℂ) (b : ℝ) (hb : 0 ≤ b) (he : w.re+b < d) :
    Energy.square (shift F B N w) ≤ Energy.square (shift F B N (w+b)) := by
  let g := fun t : ℝ => Energy.square (shift F B N (w+t))
  have hg (u : ℝ) (hu : u ∈ Icc 0 b) : DifferentiableAt ℝ g u ∧ 0 ≤ deriv g u := by
    let v := w + (u:ℂ)
    have hv : v.re < d := (add_le_add_right hu.2 w.re).trans_lt he
    let X := shift F B N v
    let M := A (Complex.exp v)
    let Y := M*X + ((N : ℂ) • X - X*B)
    have hM : ∀ i j, ‖M i j‖ ≤ L := hA _ ⟨Complex.exp_ne_zero _,by rw [Complex.norm_exp];exact Real.exp_lt_exp.mpr hv⟩
    have hY : 0 ≤ Energy.pair X Y := Energy.shifted_nonneg X M B hM hB hN
    have hh : HasDerivAt g (2*Energy.pair X Y) u := Energy.deriv (X:=fun t => shift F B N (w+t)) (by
      intro i j
      have hi := (shift_deriv F B N (hv.trans_le hd) i j).comp (h:=fun t=>w+t) (u:ℂ) ((hasDerivAt_id' (u:ℂ)).const_add w)
      simpa only [Function.comp_def,mul_one] using hi.comp_ofReal)
    exact ⟨hh.differentiableAt,hh.deriv.symm ▸ (by positivity)⟩
  have hm : MonotoneOn g (Icc 0 b) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun u h => (hg u h).1.continuousAt.continuousWithinAt)
    (fun u h => (hg u (interior_subset h)).1.differentiableWithinAt)
    (fun u h => (hg u (interior_subset h)).2)
  simpa only [g,Complex.ofReal_zero,add_zero] using hm ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb

end d2shift

/-!
## Meromorphy from a bounded logarithmic equation
-/

section d2growth

open scoped Classical Topology Matrix.Norms.Operator
variable {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (B : Mat r)

open Boxes
variable (e : power B turn = F.M)
include e
private theorem shift_value {w : ℂ} (hw : w.re<c) (N : ℕ) :
    shift F B N w = (Complex.exp w)^N • frame F B (Complex.exp w) := by
  rw [shift,Complex.exp_nat_mul,frame_exp F B e hw]

theorem growth {d : ℝ} (hd : d ≤ c) {L N : ℕ} (hA : ∀ z∈puncture d, ∀ i j, ‖A z i j‖ ≤ L)
    (hB : ∀ i j, ‖B i j‖ ≤ L) (hN : r*L+r*L ≤ N) :
    ∃ t : ℝ, ∀ z∈puncture (d-1), ∀ i j, ‖z^N * frame F B z i j‖ ≤ t := by
  let g := fun z : ℂ => Energy.square (z^N • frame F B z)
  have hc : d-1 < c := by linarith
  have hcont : ContinuousOn g (Metric.sphere (0:ℂ) (Real.exp (d-1))) := by
    intro z hz
    rw [Metric.mem_sphere,dist_zero_right] at hz
    have hm : z∈puncture c := ⟨norm_pos_iff.mp (hz.symm ▸ Real.exp_pos _),hz.trans_lt (Real.exp_lt_exp.mpr hc)⟩
    have ha (i j) := (frame_deriv F B e hm i j).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold g Energy.square
    simp only [Matrix.smul_apply,smul_eq_mul]
    fun_prop
  obtain ⟨t,ht⟩ := (isCompact_sphere _ _).bddAbove_image hcont
  refine ⟨Real.sqrt t,fun z hz i j => ?_⟩
  let w := Complex.log z
  let b := d-1-w.re
  have hw : w.re < d-1 := real_log hz
  have hb : 0≤b := sub_nonneg.mpr hw.le
  have hv : (w+(b:ℂ)).re = d-1 := by simp [b]
  have hm : Complex.exp (w+b) ∈ Metric.sphere (0:ℂ) (Real.exp (d-1)) := by
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_exp,hv]
  have h := radial F B hd hA hB hN w b hb (by dsimp [b];linarith)
  rw [shift_value F B e (hw.trans hc),shift_value F B e (hv.trans_lt hc),
    show Complex.exp w = z from Complex.exp_log hz.1] at h
  have hs := (Energy.square_bound (z^N • frame F B z) i j).trans (h.trans (ht ⟨_,hm,rfl⟩))
  simpa only [Matrix.smul_apply,smul_eq_mul,Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs

omit e in
private theorem bound (hc : ContinuousAt A 0) :
    ∃ (L : ℕ) (d : ℝ), d ≤ c ∧ (∀ z∈puncture d, ∀ i j, ‖A z i j‖ ≤ L) ∧ (∀ i j, ‖B i j‖ ≤ L) := by
  have h (i j : Fin r) : ∀ᶠ L : ℕ in atTop, ‖A 0 i j‖ < L ∧ ‖B i j‖ ≤ L := by
    obtain ⟨q,hq⟩ := exists_nat_gt (max ‖A 0 i j‖ ‖B i j‖)
    filter_upwards [eventually_ge_atTop q] with L hL
    have hh := hq.trans_le (Nat.cast_le.mpr hL)
    exact ⟨(le_max_left _ _).trans_lt hh,(le_max_right _ _).trans hh.le⟩
  obtain ⟨L,hL⟩ := (eventually_all.mpr fun i => eventually_all.mpr (h i)).exists
  have ha : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ i j, ‖A z i j‖ ≤ L := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hh : ContinuousAt (fun z => ‖A z i j‖) 0 := ((continuousAt_pi.mp (continuousAt_pi.mp hc i)) j).norm
    exact ((hh.eventually_lt continuousAt_const (hL i j).1).mono fun _ hm => hm.le).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,hA⟩ := ((eventually_le_atBot c).and (CurveTest.small ha)).exists
  exact ⟨L,d,hd,fun z hz => hA z hz.1 hz.2,fun i j => (hL i j).2⟩

theorem meromorphic (hA : ContinuousAt A 0) (i j : Fin r) : MeromorphicAt (fun z => frame F B z i j) 0 := by
  obtain ⟨L,d,hd,hL,hB⟩ := bound (c:=c) B hA
  let N := r*L+r*L
  obtain ⟨t,ht⟩ := growth F B e hd hL hB (le_refl N)
  refine ⟨N+1,?_⟩
  simp only [sub_zero,smul_eq_mul,pow_succ',mul_assoc]
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [near (c:=c)] with z hz
    exact differentiableAt_id.mul ((differentiableAt_id.pow N).mul (frame_deriv F B e hz i j).differentiableAt)
  change Tendsto _ _ (𝓝 (0 * _))
  rw [zero_mul]
  have hh : Tendsto (fun z : ℂ => ‖z‖ * t) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.mul_const t).continuousAt (x:=(0:ℂ))).tendsto
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0:ℂ)‖ < Real.exp (d-1) by simp [Real.exp_pos])] with z hz
  by_cases h : z=0
  · simp [h]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ht z ⟨h,hz⟩ i j) (norm_nonneg _)

end d2growth

end
end SharpPeriods.BoundaryDisc
