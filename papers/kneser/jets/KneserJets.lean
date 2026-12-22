import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Interpolated jets in Kneser §6.2

The formal logarithmic derivatives are formed *before* substituting
the approximate Taylor coefficients. This proof uses ordinary real
sequences and works at any fixed depth. Index 0 stores α₁.
-/

noncomputable section
open Filter
open scoped Topology
namespace KneserJets
set_option autoImplicit false

abbrev Seq := ℕ → ℝ

/-- A constant factor can be absorbed in one extra power of u on a tail. -/
def Bound (u c x : Seq) : Prop := ∃ k : ℕ, ∀ᶠ n in atTop, |x n| ≤ u n ^ k * |c n|

abbrev Poly (u x : Seq) : Prop := Bound u 1 x
abbrev Small (u x : Seq) : Prop := Bound u (fun n => Real.exp (-u n)) x
def Divisor (u x : Seq) : Prop := (∀ᶠ n in atTop, x n ≠ 0) ∧ Poly u x⁻¹
def Close (u x y : Seq) : Prop := Poly u x ∧ Small u (y-x)

variable {u c x y v w : Seq} (hu : Tendsto u atTop atTop)

private theorem Bound.plus (ha : Bound u c x) (hb : Bound u c y)
    (hu : Tendsto u atTop atTop) : Bound u c (x+y) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  refine ⟨max k l + 1, ?_⟩
  filter_upwards [hk,hl,hu.eventually_ge_atTop 2] with n hn hm hs
  have h : 1 ≤ u n := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (le_max_left k l)) (abs_nonneg (c n))
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (le_max_right k l)) (abs_nonneg (c n))
  change |x n + y n| ≤ _
  calc
    _ ≤ |x n| + |y n| := abs_add_le _ _
    _ ≤ 2 * (u n ^ (max k l) * |c n|) := by linarith
    _ ≤ u n * (u n ^ (max k l) * |c n|) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _))
    _ = _ := by rw [pow_succ', mul_assoc]

private theorem Bound.times (ha : Bound u c x) (hb : Poly u y) : Bound u c (x*y) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  refine ⟨k+l, ?_⟩
  filter_upwards [hk,hl] with n hn hm
  simp only [Pi.one_apply, abs_one, mul_one] at hm
  change |x n * y n| ≤ _
  rw [abs_mul, pow_add, mul_right_comm]
  exact mul_le_mul hn hm (abs_nonneg _) ((abs_nonneg _).trans hn)

private theorem Bound.congr (ha : Bound u c x) (he : ∀ᶠ n in atTop, |x n| = |y n|) :
    Bound u c y := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨k, ?_⟩
  filter_upwards [hk,he] with n hn hm
  rwa [← hm]

private theorem Small.decay (ha : Small u x) (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => |x n|) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := ha
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hu
  apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg (x n)) _ h
  simpa only [Function.comp_apply, abs_of_pos (Real.exp_pos _)] using hk

private theorem Close.right (ha : Close u x y) (hu : Tendsto u atTop atTop) : Poly u y := by
  have h : Poly u (y-x) := by
    refine ⟨0, ?_⟩
    filter_upwards [(Small.decay ha.2 hu).eventually_lt_const zero_lt_one] with n hn
    simpa using hn.le
  simpa only [sub_add_cancel] using h.plus ha.1 hu

private theorem Close.plus (ha : Close u x y) (hb : Close u v w)
    (hu : Tendsto u atTop atTop) : Close u (x+v) (y+w) := by
  refine ⟨ha.1.plus hb.1 hu, ?_⟩
  rw [show y+w-(x+v) = (y-x)+(w-v) by ring]
  exact ha.2.plus hb.2 hu

private theorem Close.times (ha : Close u x y) (hb : Close u v w)
    (hu : Tendsto u atTop atTop) : Close u (x*v) (y*w) := by
  refine ⟨ha.1.times hb.1, ?_⟩
  rw [show y*w-x*v = (y-x)*v+(w-v)*y by ring]
  exact (ha.2.times hb.1).plus (hb.2.times (ha.right hu)) hu

/-- The approximate divisor is eventually at least half as large. -/
theorem Close.half (ha : Close u x y) (hd : Divisor u x)
    (hu : Tendsto u atTop atTop) : ∀ᶠ n in atTop, |x n| / 2 ≤ |y n| := by
  have h := (Small.decay (ha.2.times hd.2) hu).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h,hd.1] with n hn hx
  change |(y n - x n) * (x n)⁻¹| < 1/2 at hn
  rw [abs_mul, abs_inv, ← div_eq_mul_inv, div_lt_iff₀ (abs_pos.mpr hx), abs_sub_comm] at hn
  linarith [abs_sub_abs_le_abs_sub (x n) (y n)]

theorem Close.divisor (ha : Close u x y) (hd : Divisor u x)
    (hu : Tendsto u atTop atTop) : Divisor u y := by
  have h := ha.half hd hu
  constructor
  · filter_upwards [h,hd.1] with n hn hx
    exact abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr hx)) hn)
  obtain ⟨k,hk⟩ := hd.2
  refine ⟨k+1,?_⟩
  filter_upwards [hk,h,hd.1,hu.eventually_ge_atTop 2] with n hk hn hx hu
  simp only [Pi.one_apply, abs_one, mul_one, Pi.inv_apply, abs_inv] at hk ⊢
  calc
    _ ≤ (|x n| / 2)⁻¹ := inv_anti₀ (half_pos (abs_pos.mpr hx)) hn
    _ = 2 * |x n|⁻¹ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ u n * u n ^ k :=
      mul_le_mul hu hk (inv_nonneg.mpr (abs_nonneg _)) (by linarith)
    _ = _ := (pow_succ' _ _).symm

private theorem Close.inverse (ha : Close u x y) (hd : Divisor u x)
    (hu : Tendsto u atTop atTop) : Close u x⁻¹ y⁻¹ := by
  have hd' := ha.divisor hd hu
  refine ⟨hd.2, ((ha.2.times hd.2).times hd'.2).congr ?_⟩
  filter_upwards [hd.1,hd'.1] with n hn hm
  have he : (y n-x n)*(x n)⁻¹*(y n)⁻¹ = -((y n)⁻¹-(x n)⁻¹) := by
    field_simp
    ring
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, he, abs_neg]

/-- Rational expressions in the Taylor coefficients. -/
inductive Expr
  | scalar (r : ℝ)
  | jet (i : ℕ)
  | plus (a b : Expr)
  | times (a b : Expr)
  | inverse (a : Expr)

namespace Expr
variable {A : Type*}

def eval (x : ℕ → A → ℝ) : Expr → A → ℝ
  | .scalar r => fun _ => r
  | .jet i => x i
  | .plus a b => eval x a + eval x b
  | .times a b => eval x a * eval x b
  | .inverse a => (eval x a)⁻¹

/-- At most d coefficients are needed. -/
def Uses (d : ℕ) : Expr → Prop
  | .scalar _ => True
  | .jet i => i < d
  | .plus a b | .times a b => Uses d a ∧ Uses d b
  | .inverse a => Uses d a

/-- Lean's inverse is total. Track every vanishing denominator separately. -/
def Defined (x : ℕ → A → ℝ) (t : A) : Expr → Prop
  | .scalar _ | .jet _ => True
  | .plus a b | .times a b => Defined x t a ∧ Defined x t b
  | .inverse a => Defined x t a ∧ eval x a t ≠ 0

def Safe (u : Seq) (x : ℕ → Seq) : Expr → Prop
  | .scalar _ | .jet _ => True
  | .plus a b | .times a b => Safe u x a ∧ Safe u x b
  | .inverse a => Safe u x a ∧ Divisor u (eval x a)

private theorem safe_defined {x : ℕ → Seq} {e : Expr} (h : Safe u x e) :
    ∀ᶠ n in atTop, Defined x n e := by
  induction e with
  | scalar _ | jet _ => exact Eventually.of_forall fun _ => trivial
  | plus a b ia ib | times a b ia ib => exact (ia h.1).and (ib h.2)
  | inverse a ia => exact (ia h.1).and h.2.1

private theorem uses_mono {d m : ℕ} (hd : d ≤ m) {e : Expr} (h : Uses d e) : Uses m e := by
  induction e with
  | scalar _ => trivial
  | jet i => exact lt_of_lt_of_le h hd
  | plus a b ia ib | times a b ia ib => exact ⟨ia h.1, ib h.2⟩
  | inverse a ia => exact ia h

theorem stable (hu : Tendsto u atTop atTop) {d : ℕ} {x y : ℕ → Seq}
    (hj : ∀ i < d, Close u (x i) (y i))
    {e : Expr} (h : Uses d e) (hs : Safe u x e) :
    Close u (eval x e) (eval y e) ∧ Safe u y e := by
  induction e with
  | scalar r =>
    refine ⟨⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩, trivial⟩
    · filter_upwards [hu.eventually_ge_atTop |r|] with n hn
      simpa [eval] using hn
    · filter_upwards with n
      simpa [eval] using (Real.exp_pos (-u n)).le
  | jet i => exact ⟨hj i h, trivial⟩
  | plus a b ia ib =>
    obtain ⟨ha,sa⟩ := ia h.1 hs.1
    obtain ⟨hb,sb⟩ := ib h.2 hs.2
    exact ⟨ha.plus hb hu, sa,sb⟩
  | times a b ia ib =>
    obtain ⟨ha,sa⟩ := ia h.1 hs.1
    obtain ⟨hb,sb⟩ := ib h.2 hs.2
    exact ⟨ha.times hb hu, sa,sb⟩
  | inverse a ia =>
    obtain ⟨ha,sa⟩ := ia h hs.1
    exact ⟨ha.inverse hs.2 hu, sa,ha.divisor hs.2 hu⟩

/-- Formal differentiation in Abel time, with ∂αᵣ = (r+1)αᵣ₊₁/α₁. -/
def D : Expr → Expr
  | .scalar _ => .scalar 0
  | .jet i => .times (.times (.scalar (i+2)) (.jet (i+1))) (.inverse (.jet 0))
  | .plus a b => .plus (D a) (D b)
  | .times a b => .plus (.times (D a) b) (.times a (D b))
  | .inverse a => .times (.times (.scalar (-1)) (D a)) (.times (.inverse a) (.inverse a))

private theorem uses_D {d : ℕ} {e : Expr} (h : Uses d e) : Uses (d+1) (D e) := by
  induction e with
  | scalar _ => trivial
  | jet i => exact ⟨⟨trivial,Nat.succ_lt_succ h⟩,Nat.zero_lt_succ _⟩
  | plus a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | times a b ia ib =>
    obtain ⟨ha,hb⟩ := uses_mono (Nat.le_succ _) h
    exact ⟨⟨ia h.1,hb⟩,ha,ib h.2⟩
  | inverse a ia =>
    have hh := uses_mono (Nat.le_succ _) h
    exact ⟨⟨trivial,ia h⟩,hh,hh⟩

private theorem safe_D {x : ℕ → Seq} (h₀ : Divisor u (x 0))
    {e : Expr} (h : Safe u x e) : Safe u x (D e) := by
  induction e with
  | scalar _ => trivial
  | jet _ => exact ⟨⟨trivial,trivial⟩,trivial,h₀⟩
  | plus a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | times a b ia ib => exact ⟨⟨ia h.1,h.2⟩,h.1,ib h.2⟩
  | inverse a ia => exact ⟨⟨trivial,ia h.1⟩,h,h⟩

/-- With exact differentiable jets the formal rule computes the actual
derivative at v. No differentiability of the perturbed jet is needed. -/
theorem derivative {x : ℕ → ℝ → ℝ} {v : ℝ} {d : ℕ}
    (hj : ∀ i < d, HasDerivAt (x i) ((i+2) * x (i+1) v / x 0 v) v)
    {e : Expr} (h : Uses d e) (hs : Defined x v e) :
    HasDerivAt (eval x e) (eval x (D e) v) v := by
  induction e with
  | scalar r => exact hasDerivAt_const v r
  | jet i => simpa [D, eval, div_eq_mul_inv] using hj i h
  | plus a b ia ib => exact (ia h.1 hs.1).add (ib h.2 hs.2)
  | times a b ia ib => exact (ia h.1 hs.1).mul (ib h.2 hs.2)
  | inverse a ia =>
    simpa [D, eval, div_eq_mul_inv, pow_two] using (ia h hs.1).inv hs.2

end Expr
open Expr

/-- q₀ = 1/α₁ and qⱼ₊₁ = (∂qⱼ)/qⱼ. -/
def q : ℕ → Expr
  | 0 => .inverse (.jet 0)
  | j+1 => .times (D (q j)) (.inverse (q j))

theorem q_uses (j : ℕ) : Uses (j+1) (q j) := by
  induction j with
  | zero => exact Nat.zero_lt_succ 0
  | succ j ih => exact ⟨uses_D ih,uses_mono (Nat.le_succ _) ih⟩

private theorem q_safe {x : ℕ → Seq} (h₀ : Divisor u (x 0)) (j : ℕ)
    (hq : ∀ i < j, Divisor u (eval x (q i))) : Safe u x (q j) := by
  induction j with
  | zero => exact ⟨trivial,h₀⟩
  | succ j ih =>
    have hs := ih fun i hi => hq i (Nat.lt_succ_of_lt hi)
    exact ⟨safe_D h₀ hs,hs,hq j (Nat.lt_succ_self j)⟩

/-- A rate comparable from below to U and from above to U². -/
def Band (U x : Seq) : Prop :=
  Tendsto U atTop atTop ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n in atTop, c * U n ≤ x n ∧ x n ≤ C * (U n)^2

/-- As in the height calculation, x is the *slower* rate. -/
def Gap (x y : Seq) : Prop :=
  ∀ d : ℕ, Tendsto (fun n => x n ^ d / y n) atTop (𝓝 0)

theorem Band.grows {U : Seq} (h : Band U x) : Tendsto x atTop atTop := by
  obtain ⟨hU,c,C,hc,_,he⟩ := h
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [he,hU.eventually_ge_atTop (b/c)] with n hn hm
  exact ((div_le_iff₀ hc).mp hm).trans (by rw [mul_comm]; exact hn.1)

private theorem Band.divisor {U : Seq} (h : Band U x) : Divisor u x := by
  have hx := h.grows.eventually_ge_atTop 1
  refine ⟨hx.mono (fun _ hn => ne_of_gt (zero_lt_one.trans_le hn)), 0, ?_⟩
  filter_upwards [hx] with n hn
  simpa [abs_of_nonneg (zero_le_one.trans hn)] using inv_anti₀ zero_lt_one hn

theorem Band.transfer {U : Seq} (h : Band U x) (ha : Close u x y)
    (hu : Tendsto u atTop atTop) : Band U y := by
  have hx := h.grows.eventually_ge_atTop 2
  obtain ⟨hU,c,C,hc,hC,he⟩ := h
  refine ⟨hU,c/2,2*C,half_pos hc,mul_pos zero_lt_two hC,?_⟩
  filter_upwards [he,hx,(Small.decay ha.2 hu).eventually_lt_const zero_lt_one] with n hn hm hδ
  change |y n - x n| < 1 at hδ
  obtain ⟨hl,hr⟩ := abs_lt.mp hδ
  constructor <;> linarith [hn.1, hn.2]

theorem Band.gap {U V : Seq} (hx : Band U x) (hy : Band V y)
    (h : Gap U V) : Gap x y := by
  intro d
  have xpos := hx.grows.eventually_ge_atTop 0
  have ypos := hy.grows.eventually_ge_atTop 0
  obtain ⟨_,a,A,_,hA,ha⟩ := hx
  obtain ⟨hv,b,B,hb,_,hB⟩ := hy
  have hh := (h (2*d)).const_mul (A^d / b)
  rw [mul_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [xpos,ypos] with n hn hm
    exact div_nonneg (pow_nonneg hn _) hm
  · filter_upwards [ha,hB,xpos,hv.eventually_ge_atTop 1] with n hn hm hp hV
    have hpos : 0 < b * V n := mul_pos hb (zero_lt_one.trans_le hV)
    have hx := pow_le_pow_left₀ hp hn.2 d
    calc
      _ ≤ (A * U n ^ 2)^d / (b * V n) :=
        div_le_div₀ ((pow_nonneg hp _).trans hx) hx hpos hm.1
      _ = _ := by rw [mul_pow, ← pow_mul, mul_div_mul_comm]

/-- Given exact growth bands, every formal rate computed from perturbed
coefficients retains its band and has error bounded by u^k exp(-u).
All the exact and approximate denominators are eventually nonzero.
Power gaps on the original scales pass to these bands across blocks. -/
def Statement : Prop :=
  (∀ (u : Seq) (x y U : ℕ → Seq) (d : ℕ),
    Tendsto u atTop atTop → (∀ i < d, Close u (x i) (y i)) →
    Divisor u (x 0) → (∀ j < d, Band (U j) (eval x (q j))) →
    ∀ j < d,
      Uses d (q j) ∧ (∀ᶠ n in atTop, Defined x n (q j) ∧ Defined y n (q j)) ∧
      Small u (eval y (q j) - eval x (q j)) ∧ Band (U j) (eval y (q j))) ∧
  (∀ U V x y, Band U x → Band V y → Gap U V → Gap x y)

theorem verified : Statement := by
  refine ⟨?_,fun _ _ _ _ => Band.gap⟩
  intro u x y U d hu hjet h₀ hband j hj
  have h := uses_mono (Nat.succ_le_of_lt hj) (q_uses j)
  have hs := q_safe h₀ j (fun i hi => (hband i (hi.trans hj)).divisor)
  obtain ⟨he,hs'⟩ := stable hu hjet h hs
  exact ⟨h,(safe_defined hs).and (safe_defined hs'),he.2,(hband j hj).transfer he hu⟩


/-- Increase both depths until a boundary is reached, then
exponentiate back. Only the last row and column need testing. -/
def Tower (m : ℕ) (X : ℕ → Seq) : Prop :=
  (∀ i ≤ m, Tendsto (X i) atTop atTop) ∧
  (∀ i < m, ∀ᶠ n in atTop, X i n = Real.exp (X (i+1) n))

theorem gap_exp {U V : Seq} (h : Gap U V) (hv : Tendsto V atTop atTop)
    (hx : ∀ᶠ n in atTop, x n = Real.exp (U n))
    (hy : ∀ᶠ n in atTop, y n = Real.exp (V n)) : Gap x y := by
  intro d
  have hr : Tendsto (fun n => d * U n / V n) atTop (𝓝 0) := by
    simpa only [mul_zero,pow_one,← mul_div_assoc] using (h 1).const_mul (d:ℝ)
  have hm : Tendsto (fun n => d * U n - V n) atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [hv.eventually_ge_atTop 1,hv.eventually_ge_atTop (-2*b),
      hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n ha hb hc
    rw [div_lt_iff₀ (zero_lt_one.trans_le ha)] at hc
    linarith
  apply (Real.tendsto_exp_atBot.comp hm).congr'
  filter_upwards [hx,hy] with n ha hb
  rw [Function.comp_apply,ha,hb,Real.exp_sub,Real.exp_nat_mul]

def BoundaryTest : Prop :=
  ∀ (m l : ℕ) (X Y : ℕ → Seq), Tower m X → Tower l Y →
    (∀ i ≤ m, ∀ j ≤ l, i = m ∨ j = l → Gap (X i) (Y j) ∨ Gap (Y j) (X i)) →
    ∀ i ≤ m, ∀ j ≤ l, Gap (X i) (Y j) ∨ Gap (Y j) (X i)

theorem boundary_suffices : BoundaryTest := by
  intro m l X Y hX hY hh
  have step (k : ℕ) : ∀ i ≤ m, m-i ≤ k → ∀ j ≤ l,
      Gap (X i) (Y j) ∨ Gap (Y j) (X i) := by
    induction k with
    | zero =>
      intro i hi hk j hj
      exact hh i hi j hj (.inl (by omega))
    | succ k ih =>
      intro i hi hk j hj
      rcases hi.eq_or_lt with he | hi'
      · exact hh i hi j hj (.inl he)
      rcases hj.eq_or_lt with he | hj'
      · exact hh i hi j hj (.inr he)
      rcases ih (i+1) hi' (by omega) (j+1) hj' with hs | hs
      · exact .inl (gap_exp hs (hY.1 (j+1) hj') (hX.2 i hi') (hY.2 j hj'))
      · exact .inr (gap_exp hs (hX.1 (i+1) hi') (hY.2 j hj') (hX.2 i hi'))
  exact fun i hi => step (m-i) i hi le_rfl

end KneserJets
