import KneserScales
import KneserGrowth
import AbelFormalization.Stirling

/-!
# Recovering rates from the initial approximate Taylor coefficients

Multiplication by the appropriate powers of the initial argument leaves an
error of order at most its reciprocal. Solve the monic Stirling system one
row at a time. All estimates concern actual sequence values on a tail.
-/

set_option autoImplicit false

noncomputable section
namespace KneserRates

open Filter KneserJets AbelFormalization
open scoped Topology

variable {R : Type*} [CommRing R] {M u x y : Seq} {f : R →+* Tail}

def Scalars (M : Seq) (f : R →+* Tail) : Prop :=
  ∀ c : ℝ, RationalAt M f (fun _ => c)

theorem RationalAt.pow (hx : RationalAt M f x) (j : ℕ) : RationalAt M f (x^j) := by
  induction j with
  | zero => rw [pow_zero]; exact RationalAt.value 1 (by simp)
  | succ j ih => rw [pow_succ]; exact ih.mul hx

/-- Rational approximation with error polynomial times exp(-u). -/
def Approx (M : Seq) (f : R →+* Tail) (u x : Seq) : Prop :=
  ∃ y, RationalAt M f y ∧ Small u (y-x)

theorem Approx.exact (hx : RationalAt M f x) : Approx M f u x :=
  ⟨x,hx,0, by filter_upwards with n; simp [le_of_lt (Real.exp_pos _)]⟩

theorem Approx.congr (hx : Approx M f u x) (he : x =ᶠ[atTop] y) : Approx M f u y := by
  obtain ⟨z,hz,hh⟩ := hx
  exact ⟨z,hz,hh.congr (he.mono fun n h => congrArg (fun t => |z n - t|) h)⟩

theorem Approx.add (hx : Approx M f u x) (hy : Approx M f u y)
    (hu : Tendsto u atTop atTop) : Approx M f u (x+y) := by
  obtain ⟨z,hz,hh⟩ := hx
  obtain ⟨w,hw,hk⟩ := hy
  refine ⟨z+w,hz.add hw,?_⟩
  rw [show z+w-(x+y) = (z-x)+(w-y) by abel]
  exact hh.plus hk hu

theorem Approx.scale (hx : Approx M f u x) (hc : Scalars M f)
    (hu : Tendsto u atTop atTop) (c : ℝ) : Approx M f u (fun n => c * x n) := by
  obtain ⟨z,hz,hh⟩ := hx
  refine ⟨(fun _ => c)*z,(hc c).mul hz,?_⟩
  have hp : Poly u (fun _ => c) := poly_limit hu tendsto_const_nhds
  apply (hh.times hp).congr
  filter_upwards with n
  simp only [Pi.mul_apply, Pi.sub_apply]
  congr 1
  ring

theorem Approx.sum (hc : Scalars M f) (hu : Tendsto u atTop atTop)
    (g : ℕ → Seq) (s : Finset ℕ) (h : ∀ j ∈ s, Approx M f u (g j)) :
    Approx M f u (∑ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Approx.exact (hc 0)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) hu

/-- The absolute Taylor error multiplied by x^(d+1) stays bounded. -/
def InitialError (x y a : Seq) (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, |y n - a n| * x n ^ (d+1) ≤ C

theorem InitialError.rescale {a : Seq} {d r : ℕ} (he : InitialError x y a d)
    (hx : Tendsto x atTop atTop) (hr : r ≤ d) :
    Small (depth x 1) (x^r * y - x^r * a) := by
  obtain ⟨C,hC⟩ := he
  refine ⟨1,?_⟩
  filter_upwards [hC,hx.eventually_ge_atTop 1,(depth_top hx 1).eventually_ge_atTop C]
    with n hh hx hlog
  have hp := zero_lt_one.trans_le hx
  change |x n ^ r * y n - x n ^ r * a n| ≤ Real.log (x n)^1 * |Real.exp (- Real.log (x n))|
  rw [pow_one, abs_of_pos (Real.exp_pos _), Real.exp_neg, Real.exp_log hp, ← div_eq_mul_inv,
    le_div_iff₀ hp, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
  calc
    _ = |y n - a n| * x n^(r+1) := by rw [pow_succ]; ring
    _ ≤ |y n - a n| * x n^(d+1) := by gcongr
    _ ≤ _ := hh.trans hlog

theorem InitialError.poly {a : Seq} {d : ℕ} (he : InitialError x y a d)
    (hx : Tendsto x atTop atTop) (ha : Poly x a) : Poly x y := by
  have ht := (he.rescale hx (Nat.zero_le d)).decay (depth_top hx 1)
  simp only [pow_zero, one_mul] at ht
  have hz : Tendsto (y-a) atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).2 ht
  simpa only [sub_add_cancel] using (poly_limit hx hz).plus ha hx

variable {A : ℝ → ℝ} {Y : ℕ → Seq} {d : ℕ}

theorem initial_approx (hA : IsAbel A) (hc : Scalars M f)
    (hx : Tendsto x atTop atTop) (hx' : RationalAt M f x)
    (hy : ∀ j < d, RationalAt M f (Y j))
    (he : ∀ j < d, InitialError x (Y j) (alpha A x j) d) :
    ∀ j < d, Approx M f (depth x 1) (alpha A (depth x 1) j) := by
  let u := depth x 1
  have hu := depth_top hx 1
  have hd : ∀ r : ℕ, 0 < r → r ≤ d →
      Approx M f u (fun n => iteratedDeriv r A (u n)) := by
    intro r
    induction r using Nat.strong_induction_on with | h r ih =>
    intro hr hr'
    have hj : r-1 < d := by omega
    have hs : Approx M f u (x^r * alpha A x (r-1)) :=
      ⟨_, (hx'.pow r).mul (hy _ hj), (he _ hj).rescale hx hr'⟩
    let g (j n : ℕ) := (signedStirling r j : ℝ) * iteratedDeriv j A (u n)
    have hsum : Approx M f u (∑ j ∈ Finset.range r, g j) := by
      apply Approx.sum hc hu
      intro j hj
      by_cases h0 : j = 0
      · subst j
        simpa [g, signedStirling_zero hr] using Approx.exact (u := u) (hc 0)
      · have hlt := Finset.mem_range.mp hj
        exact (ih j hlt (by omega) (by omega)).scale hc hu _
    apply ((hs.scale hc hu r.factorial).add (hsum.scale hc hu (-1)) hu).congr
    filter_upwards [hu.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with n hn hp
    have he := hA.iteratedDeriv_transport_normalized r hr (u n) hn
    have hex : Real.exp (u n) = x n := Real.exp_log hp
    have hsrr : signedStirling r r = 1 := by
      simpa only [signedStirling, descPochhammer_natDegree] using
        (monic_descPochhammer ℤ r).coeff_natDegree
    rw [polynomialJet_descPochhammer, Finset.sum_range_succ, hsrr,
      Int.cast_one, one_mul, Real.exp_nat_mul, E, hex] at he
    have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Finset.sum_apply,
      alpha, show r-1+1=r by omega, neg_one_mul, g]
    rw [mul_left_comm, mul_div_cancel₀ _ hfac, he]
    abel
  intro j hj
  have h := (hd (j+1) (by omega) hj).scale hc hu ((j+1).factorial : ℝ)⁻¹
  apply h.congr
  filter_upwards with n
  exact (div_eq_inv_mul _ _).symm

/-- Every safe inversion can be cleared in the original polynomial ring. -/
theorem rational_expr (hc : Scalars M f) (hle : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ M n)
    (hy : ∀ i < d, RationalAt M f (Y i)) {e : Expr} (he : Expr.Uses d e)
    (hs : Expr.Safe u Y e) : RationalAt M f (Expr.eval Y e) := by
  induction e with
  | scalar r => exact hc r
  | jet i => exact hy i he
  | plus a b ih ik => exact (ih he.1 hs.1).add (ik he.2 hs.2)
  | times a b ih ik => exact (ih he.1 hs.1).mul (ik he.2 hs.2)
  | inverse a ih => exact (ih he hs.1).inv ⟨hs.2.1, poly_le hle hs.2.2⟩

theorem approximate_rates (hA : IsAbel A) (hc : Scalars M f)
    (hu : Tendsto u atTop atTop) (hle : ∀ᶠ n in atTop, u n ≤ M n)
    (ha : ∀ j < d, Approx M f u (alpha A u j)) {j : ℕ} (hj : j < d) :
    ∃ z, RationalAt M f z ∧ Band (depth u j) z := by
  classical
  let y (i : ℕ) : Seq := if h : i < d then (ha i h).choose else 0
  have hY (i : ℕ) (hi : i < d) : RationalAt M f (y i) ∧ Small u (y i - alpha A u i) := by
    simpa only [y, dite_eq_left hi] using (ha i hi).choose_spec
  have hclose (i : ℕ) (hi : i < d) : Close u (alpha A u i) (y i) :=
    ⟨alpha_bounded hA hu i,(hY i hi).2⟩
  have huses := Expr.uses_mono (Nat.succ_le_of_lt hj) (q_uses j)
  have hs := q_safe (alpha_divisor hA hu) j (fun i _ => (exact_band hA hu i).divisor)
  obtain ⟨hh, hs'⟩ := Expr.stable hu hclose huses hs
  exact ⟨_, rational_expr hc ((hu.eventually_ge_atTop 0).and hle)
    (fun i hi => (hY i hi).1) huses hs', (exact_band hA hu j).transfer hh hu⟩

end KneserRates
