import KneserTail
import AbelFormalization.HigherDerivatives
import AbelFormalization.LogBound
import AbelFormalization.LowerDerivativeBounds

/-!
# Exact growth in the simultaneous height argument, §6.2

We prove the asymptotic equivalence in Boshernitzan, *Hardy fields
and existence of transexponential functions*, Proposition 3.12 and
(3.13), for u and v = A(u). We differentiate with respect to v
on a tail by using d/du divided by A'(u). At depth j write
U = log^[j] u and b = 1/A'(U). The error qⱼ − b and all its
fixed v-derivatives grow at most polynomially in log U. Dividing
the error by b gives exponential decay at that next scale.
-/

noncomputable section
open Filter Function
open scoped Topology

namespace KneserJets

open Tail AbelFormalization
set_option autoImplicit false

def alpha (A : Fn) (u : Seq) (i : ℕ) : Seq :=
  fun n => iteratedDeriv (i+1) A (u n) / ((i+1).factorial : ℝ)

private def scale (j : ℕ) : Fn := Real.log^[j]
private def b (A : Fn) (j : ℕ) : Fn := fun x => (deriv A (scale j x))⁻¹
private def coeff (A : Fn) (j i : ℕ) : Fn :=
  fun x => iteratedDeriv (i+1) A (scale j x) / ((i+1).factorial : ℝ)

private theorem scale_step (j : ℕ) (x : ℝ) : scale (j+1) x = Real.log (scale j x) :=
  iterate_succ_apply' _ _ _

private theorem grows (j : ℕ) : Tendsto (scale j) atTop atTop := by
  induction j with
  | zero => exact tendsto_id
  | succ j ih =>
    have h : scale (j+1) = Real.log ∘ scale j := funext (scale_step j)
    rw [h]
    exact Real.tendsto_log_atTop.comp ih

variable {A : Fn} (hA : IsAbel A)

private theorem coeff_zero (j : ℕ) : coeff A j 0 = fun x => deriv A (scale j x) := by
  ext x
  simp [coeff]

include hA

private theorem coeff_small (j i : ℕ) : Estimate (scale j) 1 (coeff A j i) := by
  have h : Tendsto (coeff A j i) atTop (𝓝 0) := by
    have he := ((hA.tendsto_iteratedDeriv_atTop (i+1) (by omega)).comp
      (grows j)).div_const ((i+1).factorial : ℝ)
    rw [zero_div] at he
    exact he
  apply Estimate.of_poly 0
  simpa using (tendsto_zero_iff_abs_tendsto_zero _).mp h |>.eventually_le_const zero_lt_one

theorem alpha_bounded {u : Seq} (hu : Tendsto u atTop atTop) (i : ℕ) :
    Poly u (alpha A u i) :=
  coeff_small hA 0 i u hu

private theorem F_ne : ∀ᶠ t in atTop, deriv A t ≠ 0 :=
  (eventually_gt_atTop 0).mono fun t ht => (hA.deriv_pos t ht).ne'

private theorem b_ne (j : ℕ) : ∀ᶠ t in atTop, b A j t ≠ 0 :=
  ((grows j).eventually (F_ne hA)).mono fun _ hn => inv_ne_zero hn

private theorem b_bounds (j : ℕ) :
    ∀ᶠ t in atTop, scale j t ≤ b A j t ∧ b A j t ≤ scale j t ^ 2 := by
  filter_upwards [(grows j).eventually hA.eventually_deriv_le_inv,
    (grows j).eventually hA.eventually_inv_deriv_le_sq,
    (grows j).eventually_gt_atTop 0] with x hl hr hx
  exact ⟨(le_inv_comm₀ hx (hA.deriv_pos _ hx)).mpr hl,hr⟩

private theorem b_bound (j : ℕ) : Estimate (scale j) 1 (b A j) := by
  apply Estimate.of_poly 2
  filter_upwards [b_bounds hA j, (grows j).eventually_ge_atTop 0] with x hx hp
  rw [abs_of_nonneg (hp.trans hx.1)]; exact hx.2

theorem alpha_divisor {u : Seq} (hu : Tendsto u atTop atTop) : Divisor u (alpha A u 0) := by
  have he : alpha A u 0 = deriv A ∘ u := by ext; simp [alpha]
  rw [he]
  exact ⟨hu.eventually (F_ne hA), b_bound hA 0 u hu⟩

private theorem b_step (j : ℕ) : b A j =ᶠ[atTop] scale j * b A (j+1) := by
  filter_upwards [(grows j).eventually_gt_atTop 0, (grows (j+1)).eventually_gt_atTop 0]
    with t ht hp
  have he := hA.deriv_abel hp
  have hl : Real.exp (scale (j+1) t) = scale j t := by rw [scale_step,Real.exp_log ht]
  rw [E,hl] at he
  simp only [b,Pi.mul_apply, ← he, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

private theorem scale_der (j : ℕ) : Der (deriv A) (scale j) (b A j) := by
  induction j with
  | zero =>
    filter_upwards [F_ne hA] with x hx
    change HasDerivAt id (deriv A x * (deriv A x)⁻¹) x
    rw [mul_inv_cancel₀ hx]
    exact hasDerivAt_id x
  | succ j ih =>
    have he : scale (j+1) = Real.log ∘ scale j := funext (scale_step j)
    filter_upwards [ih,b_step hA j,(grows j).eventually_gt_atTop 0] with x hx hb hp
    rw [he]
    apply ((Real.hasDerivAt_log hp.ne').comp x hx).congr_deriv
    simp only [hb,Pi.mul_apply]
    field_simp

private theorem coeff_der (j i : ℕ) : Der (deriv A) (coeff A j i)
    ((fun _ => (i : ℝ)+2) * coeff A j (i+1) * b A j) := by
  filter_upwards [scale_der hA j,(grows j).eventually_gt_atTop 0] with x hx hp
  have ha (n : ℕ) : AnalyticAt ℝ (iteratedDeriv n A) (scale j x) := by
    induction n with
    | zero => simpa using hA.analytic _ hp
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have he := (((ha (i+1)).differentiableAt.hasDerivAt).comp x hx).div_const
    ((i+1).factorial : ℝ)
  apply he.congr_deriv
  change deriv (iteratedDeriv (i+1) A) _ * _ / _ = _ * (((i : ℝ)+2) *
    (iteratedDeriv (i+1+1) A _ / ((i+1+1).factorial : ℝ)) * _)
  rw [← iteratedDeriv_succ, Nat.factorial_succ (i+1)]
  push_cast
  have h : (i : ℝ) + 2 ≠ 0 := ne_of_gt (by positivity)
  rw [show (i : ℝ)+1+1 = i+2 by ring]
  field_simp

/-- Controlling coefficients of every order simultaneously closes the
derivative recursion, since the reciprocal of the first is controlled. -/
private theorem coeff_jet (j k : ℕ) : ∀ i, Jet (deriv A) (scale j) 1 k (coeff A j i) := by
  induction k with
  | zero => exact coeff_small hA j
  | succ k ih =>
    have h0 := ih 0
    rw [coeff_zero] at h0
    have hb : Jet (deriv A) (scale j) 1 k (b A j) :=
      h0.inv ((grows j).eventually (F_ne hA)) (b_bound hA j) (grows j)
    intro i
    refine ⟨coeff_small hA j i,_,coeff_der hA j i,?_⟩
    exact ((Jet.const _ (grows j)).mul (ih (i+1)) (grows j)).mul hb (grows j)

private theorem b_all (j : ℕ) : All (deriv A) (scale j) 1 (b A j) := by
  intro k
  have h0 := coeff_jet hA j k 0
  rw [coeff_zero] at h0
  exact h0.inv ((grows j).eventually (F_ne hA)) (b_bound hA j) (grows j)

private theorem b_inv_all (j : ℕ) : All (deriv A) (scale j) 1 (b A j)⁻¹ := by
  have he : (b A j)⁻¹ = coeff A j 0 := by ext; simp [b, coeff_zero]
  rw [he]
  exact fun k => coeff_jet hA j k 0

private theorem inv_scale_all (j : ℕ) :
    All (deriv A) (scale (j+1)) (tiny (scale (j+1))) (scale j)⁻¹ := by
  have hU := (grows j).eventually_gt_atTop 0
  have hb : Estimate (scale (j+1)) (tiny (scale (j+1))) (scale j)⁻¹ := by
    apply Estimate.of_le 0
    filter_upwards [hU] with x hx
    simp [tiny,scale_step,Real.exp_neg,Real.exp_log hx]
  have hd : Der (deriv A) (scale j)⁻¹
      ((scale j)⁻¹ * ((fun _ => -1) * b A (j+1))) := by
    refine ((scale_der hA j).inv (hU.mono fun _ h => h.ne')).congr_right ?_
    filter_upwards [hU, b_step hA j] with x hx he
    simp only [Pi.mul_apply, Pi.inv_apply, he]
    field_simp
  intro k
  induction k with
  | zero => exact hb
  | succ k ih =>
    refine ⟨hb,_,hd,?_⟩
    exact ih.mul ((Jet.const _ (grows _)).mul (b_all hA (j+1) k) (grows _)) (grows _)

omit hA

/-! ## Logarithmic derivatives in the Abel coordinate -/

private def logDer (F f : Fn) : Fn := delta F f * f⁻¹

private theorem logDer_mul {F f g h f' g' : Fn} (he : h =ᶠ[atTop] f*g)
    (hf : Der F f f') (hg : Der F g g')
    (hn : ∀ᶠ x in atTop, F x ≠ 0) (hnf : ∀ᶠ x in atTop, f x ≠ 0)
    (hng : ∀ᶠ x in atTop, g x ≠ 0) :
    logDer F h =ᶠ[atTop] logDer F f + logDer F g := by
  have dh := (hf.mul hg).congr_left he.symm
  filter_upwards [dh.eq_delta hn,hf.eq_delta hn,hg.eq_delta hn,he,hnf,hng]
    with x hx hy hz hw ha hb
  simp only [logDer,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,← hx,← hy,← hz,hw]
  field_simp

include hA

private theorem b_log_step (j : ℕ) :
    logDer (deriv A) (b A j) =ᶠ[atTop] b A (j+1) + logDer (deriv A) (b A (j+1)) := by
  have hs := (grows j).eventually_gt_atTop 0
  have hu := scale_der hA j
  have hg := (b_all hA (j+1)).der (F_ne hA)
  apply (logDer_mul (b_step hA j) hu hg (F_ne hA) (hs.mono fun _ h => h.ne')
    (b_ne hA (j+1))).trans
  filter_upwards [hu.eq_delta (F_ne hA), b_step hA j, hs] with x hd he hp
  simp only [logDer,Pi.add_apply,Pi.mul_apply,Pi.inv_apply, ← hd,he]
  field_simp

omit hA

open Expr

private def Q (A : Fn) (j : ℕ) : Fn := eval (coeff A 0) (q j)

private theorem defined_D {x : ℕ → Fn} {t : ℝ} (h₀ : x 0 t ≠ 0) {e : Expr}
    (h : Defined x t e) : Defined x t (D e) := by
  induction e with
  | scalar _ => trivial
  | jet _ => exact ⟨⟨trivial,trivial⟩,trivial,h₀⟩
  | plus a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | times a b ia ib => exact ⟨⟨ia h.1,h.2⟩,h.1,ib h.2⟩
  | inverse a ia => exact ⟨⟨trivial,ia h.1⟩,h,h⟩

include hA

private theorem eval_der (e : Expr) (h : ∀ᶠ t in atTop, Defined (coeff A 0) t e) :
    Der (deriv A) (eval (coeff A 0) e) (eval (coeff A 0) (D e)) := by
  induction e with
  | scalar c => exact Der.const c
  | jet i => simp only [Expr.eval,D,coeff_zero]; exact coeff_der hA 0 i
  | plus a b ia ib =>
    exact (ia (h.mono fun _ v => v.1)).add (ib (h.mono fun _ v => v.2))
  | times a b ia ib =>
    exact (ia (h.mono fun _ v => v.1)).mul (ib (h.mono fun _ v => v.2))
  | inverse a ia => exact (ia (h.mono fun _ v => v.1)).inv (h.mono fun _ v => v.2)

private theorem q_step (j : ℕ) (h : ∀ᶠ t in atTop, Defined (coeff A 0) t (q j)) :
    Q A (j+1) =ᶠ[atTop] logDer (deriv A) (Q A j) := by
  filter_upwards [(eval_der hA _ h).eq_delta (F_ne hA)] with x hx
  exact congrArg (fun y => y * (Q A j x)⁻¹) hx

omit hA

/-! ## The error after division by the leading term -/

private def relative (A : Fn) (j : ℕ) : Fn :=
  (b A j)⁻¹ * (Q A j - b A j)

private def W (A : Fn) (j : ℕ) : Fn := 1 + relative A j

private def ErrorBound (A : Fn) (j : ℕ) : Prop :=
  All (deriv A) (scale (j+1)) 1 (Q A j - b A j)

include hA

private theorem relative_tiny {j : ℕ} (he : ErrorBound A j) :
    All (deriv A) (scale (j+1)) (tiny (scale (j+1))) (relative A j) := by
  have hh := (inv_scale_all hA j).mul (b_inv_all hA (j+1)) (grows (j+1))
  have hv : (scale j)⁻¹ * (b A (j+1))⁻¹ =ᶠ[atTop] (b A j)⁻¹ := by
    filter_upwards [b_step hA j] with x hx
    simp only [Pi.mul_apply,Pi.inv_apply,hx,mul_inv_rev]
    exact mul_comm _ _
  exact (hh.congr hv).mul he (grows (j+1))

private theorem W_limit {j : ℕ} (he : ErrorBound A j) : Tendsto (W A j) atTop (𝓝 1) := by
  have hh := (relative_tiny hA he).base.decay (grows (j+1))
  have hv := ((tendsto_zero_iff_abs_tendsto_zero _).mpr hh).const_add 1
  rw [add_zero] at hv
  exact hv

private theorem W_bounds {j : ℕ} (he : ErrorBound A j) :
    ∀ᶠ x in atTop, 1/2 ≤ W A j x ∧ W A j x ≤ 2 :=
  ((W_limit hA he).eventually_const_le (by norm_num)).and
    ((W_limit hA he).eventually_le_const (by norm_num))

private theorem W_ne {j : ℕ} (he : ErrorBound A j) : ∀ᶠ x in atTop, W A j x ≠ 0 :=
  (W_bounds hA he).mono fun _ hx => ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)

private theorem Q_factor (j : ℕ) : Q A j =ᶠ[atTop] b A j * W A j := by
  filter_upwards [b_ne hA j] with x hx
  simp only [W,relative,Pi.add_apply,Pi.mul_apply,Pi.one_apply,Pi.inv_apply,Pi.sub_apply]
  rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul, add_sub_cancel]

private theorem W_all {j : ℕ} (he : ErrorBound A j) :
    All (deriv A) (scale (j+1)) 1 (W A j) := by
  have hg := grows (j+1)
  exact fun k => (Jet.const 1 hg).add ((relative_tiny hA he k).of_tiny hg _) hg

private theorem W_log_tiny {j : ℕ} (he : ErrorBound A j) :
    All (deriv A) (scale (j+1)) (tiny (scale (j+1))) (logDer (deriv A) (W A j)) := by
  have hr := relative_tiny hA he
  have hg := grows (j+1)
  have hn := F_ne hA
  have hb : Estimate (scale (j+1)) 1 (W A j)⁻¹ := by
    apply Estimate.of_poly 1
    filter_upwards [W_bounds hA he,hg.eventually_ge_atTop 2] with x hx hu
    have hp : 0 < W A j x := lt_of_lt_of_le (by norm_num) hx.1
    rw [Pi.inv_apply, abs_of_pos (inv_pos.mpr hp),pow_one]
    exact (inv_le_comm₀ hp (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using hx.1) |>.trans hu
  have hi : All (deriv A) (scale (j+1)) 1 (W A j)⁻¹ :=
    fun k => (W_all hA he k).inv (W_ne hA he) hb hg
  have hd := (Der.const 1).add (hr.der hn)
  rw [zero_add] at hd
  exact ((hr.diff hn).congr (hd.eq_delta hn)).mul hi hg

/-! ## Induction on the number of logarithmic derivatives -/

private theorem defined_and_error (j : ℕ) :
    (∀ᶠ x in atTop, Defined (coeff A 0) x (q j)) ∧ ErrorBound A j := by
  have hn := F_ne hA
  have hz : ∀ᶠ x in atTop, coeff A 0 0 x ≠ 0 := by rw [coeff_zero]; exact hn
  induction j with
  | zero =>
    refine ⟨hz.mono (fun _ hx => ⟨trivial,hx⟩), ?_⟩
    have h0 : Q A 0 = b A 0 := by simp only [Q,q,Expr.eval,coeff_zero]; rfl
    unfold ErrorBound
    rw [h0,sub_self]
    exact fun _ => Jet.const 0 (grows 1)
  | succ j ih =>
    obtain ⟨hd, he⟩ := ih
    constructor
    · filter_upwards [hz,hd,Q_factor hA j,b_ne hA j,W_ne hA he] with x hx hd' hq hb hw
      refine ⟨defined_D hx hd', hd', ?_⟩
      change Q A j x ≠ 0
      rw [hq]
      exact mul_ne_zero hb hw
    · -- Two steps of the leading-term recursion leave only functions
      -- bounded at scale j+2, plus the logarithmic derivative of W.
      have hh := logDer_mul (Q_factor hA j) ((b_all hA j).der hn)
        ((W_all hA he).der hn) hn (b_ne hA j) (W_ne hA he)
      have hQ : b A (j+2) + logDer (deriv A) (b A (j+2)) + logDer (deriv A) (W A j)
          =ᶠ[atTop] Q A (j+1) - b A (j+1) := by
        filter_upwards [q_step hA j hd,hh,b_log_step hA j,b_log_step hA (j+1)]
          with x hq hl hl' hl''
        simp only [Pi.add_apply,Pi.sub_apply,hq,hl,hl',hl'',Nat.add_assoc]
        ring
      have hg := grows (j+2)
      have hb := b_all hA (j+2)
      have hv := (hb.diff hn).mul (b_inv_all hA (j+2)) hg
      have hw : All (deriv A) (scale (j+2)) 1 (logDer (deriv A) (W A j)) :=
        fun k => (W_log_tiny hA he k).of_tiny (grows (j+1)) _
      exact ((hb.add hv hg).add hw hg).congr hQ

omit hA

/-! ## Evaluation along any sequence tending to infinity -/

private theorem eval_at (u : Seq) (n : ℕ) (e : Expr) :
    Expr.eval (alpha A u) e n = Expr.eval (coeff A 0) e (u n) := by
  induction e with
  | scalar _ => rfl
  | jet i => rfl
  | plus a b ha hb => simp only [Expr.eval,Pi.add_apply,ha,hb]
  | times a b ha hb => simp only [Expr.eval,Pi.mul_apply,ha,hb]
  | inverse a ha => simp only [Expr.eval,Pi.inv_apply,ha]

include hA

/-- On the true coefficients, qⱼ lies between half the j-th logarithm
and twice its square, eventually. -/
theorem exact_band {u : Seq} (hu : Tendsto u atTop atTop) (j : ℕ) :
    Band (fun n => Real.log^[j] (u n)) (Expr.eval (alpha A u) (q j)) := by
  have he := (defined_and_error hA j).2
  refine ⟨(grows j).comp hu,1/2,2,by norm_num,by norm_num,?_⟩
  filter_upwards [hu.eventually (b_bounds hA j),hu.eventually (W_bounds hA he),
    hu.eventually (Q_factor hA j), hu.eventually ((grows j).eventually_ge_atTop 0)]
    with n hb hw hq hp
  rw [eval_at]
  change 1/2 * scale j (u n) ≤ Q A j (u n) ∧ Q A j (u n) ≤ 2 * scale j (u n)^2
  rw [hq,Pi.mul_apply,mul_comm (b A j (u n))]
  exact ⟨mul_le_mul hw.1 hb.1 hp (le_trans (by norm_num) hw.1),
    mul_le_mul hw.2 hb.2 (hp.trans hb.1) (by norm_num)⟩

/-- The approximation by the reciprocal derivative has relative error
tending to zero at every fixed depth. -/
theorem exact_ratio {u : Seq} (hu : Tendsto u atTop atTop) (j : ℕ) :
    Tendsto (fun n => Expr.eval (alpha A u) (q j) n * deriv A (Real.log^[j] (u n)))
      atTop (𝓝 1) := by
  have he := (defined_and_error hA j).2
  apply ((W_limit hA he).comp hu).congr'
  filter_upwards [hu.eventually (Q_factor hA j),hu.eventually ((grows j).eventually (F_ne hA))]
    with n hq hn
  rw [eval_at]
  change W A j (u n) = Q A j (u n) * deriv A (scale j (u n))
  simp only [hq,Pi.mul_apply,b]
  field_simp

omit hA

/-- Closed statement of the estimates used in the simultaneous height bound. -/
def Growth : Prop :=
  ∀ A : ℝ → ℝ, IsAbel A → ∀ u : Seq, Tendsto u atTop atTop →
    Divisor u (alpha A u 0) ∧ ∀ j, Poly u (alpha A u j) ∧
      Band (fun n => Real.log^[j] (u n)) (Expr.eval (alpha A u) (q j)) ∧
      Tendsto (fun n => Expr.eval (alpha A u) (q j) n * deriv A (Real.log^[j] (u n)))
        atTop (𝓝 1)

theorem growth : Growth :=
  fun _ ha _ hu => ⟨alpha_divisor ha hu, fun j =>
    ⟨alpha_bounded ha hu j, exact_band ha hu j, exact_ratio ha hu j⟩⟩

/-- info: 'KneserJets.growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms growth

end KneserJets
