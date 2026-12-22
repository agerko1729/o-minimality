/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneExchange, SceneLine, SceneComparable, SceneVariation)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields analytic on the square. -/
module

public import Speissegger.Scalar.Bounded
public import Hilbert16.Interior.SceneCollect

@[expose] public section

/-! # Exchanging the two clocks on a nonstationary annulus -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac Diagonal

variable {𝒱 : System} {U : Generic 𝒱.Index} {t z : Reading 𝒱}

theorem transverse.swap {x : Point 𝒱.Index} (h : transverse t z x)
    {v : Plane} (hv : speed t x v ≠ 0) : transverse z t x := by
  obtain ⟨w,ht,hz⟩ := h
  refine ⟨speed z x w • v - speed z x v • w,?_,?_⟩
  · unfold speed
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  unfold speed at *
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ht,mul_zero,sub_zero]
  exact mul_ne_zero hz hv

theorem joint_swap {Q : Type} {n : ℕ} (r β : Fin n → ℚ) (a : Space Q n) (t v : ℝ) :
    joint β r a v t = joint r β a t v := by simp only [joint,add_comm]

namespace Sheet
variable (A : Sheet 𝒱 U)

theorem reverse_price (x : Point 𝒱.Index) :
    (A.B x.1)⁻¹*Real.exp (((-A.k:ℚ):ℝ)*A.v x+((-A.l:ℚ):ℝ)*A.t x) = (A.price x)⁻¹ := by
  simp only [Rat.cast_neg,neg_mul,← neg_add_rev,Real.exp_neg,price,mul_inv_rev,mul_comm]

theorem exchange : ∃ b, LocalFrame 𝒱 U A.v A.t b := by
  obtain ⟨e,he⟩ := A.sign
  refine ⟨Damping.flip e A.dir,A.frame.state,A.frame.clock,A.frame.vertical,?_,?_⟩
  · filter_upwards [he,A.frame.inc,A.slope A.dir] with x h hi hs
    rw [Damping.flipped,hs,← mul_assoc]
    exact mul_pos h hi
  exact (A.frame.cross.and A.frame.inc).mono fun x h => transverse.swap h.1 h.2.ne'

def swap : Sheet 𝒱 U where
  t := A.v
  v := A.t
  dir := A.exchange.choose
  frame := A.exchange.choose_spec
  smooth := A.smooth.mono fun _ h => h.symm
  Q := A.Q
  n := A.n
  point := A.point
  a := A.a
  r := A.β
  β := A.r
  powers i := (A.powers i).symm
  limit := A.limit.congr' (.of_forall fun _ => (joint_swap ..).symm)
  f w := (A.f w)⁻¹
  analytic := A.analytic.inv A.active
  active := inv_ne_zero A.active
  B x := (A.B x)⁻¹
  positive := A.positive.mono fun _ h => inv_pos.mpr h
  l := -A.k
  k := -A.l
  tracked := A.tracked.inv.congr (.of_forall fun x => (A.reverse_price x).symm)
  motion := by
    filter_upwards [A.motion,A.price_pos,A.unit_limit.eventually_ne A.active] with x h hp hv
    rw [A.reverse_price,joint_swap,h]
    change _ = (A.price x)⁻¹*(A.f (A.current x))⁻¹*(A.price x*A.f (A.current x)*_)
    change A.f (A.current x) ≠ 0 at hv
    field_simp

theorem swap_price (x) : A.swap.price x = (A.price x)⁻¹ := A.reverse_price x

end Sheet
end Speissegger.Scalar
end

/-! # Residual state after an affine change in logarithmic coordinates -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac

variable {𝒱 : System} {U : Generic 𝒱.Index} {t v : Reading 𝒱} {b : Bool}

def residual (t v : Reading 𝒱) (s h : 𝒱.Index → ℝ) (x : Point 𝒱.Index) :=
  v x-s x.1*t x-h x.1

variable (s h : 𝒱.Index → ℝ) {x : Point 𝒱.Index}

theorem Smooth.residual (ht : Smooth t x) (hv : Smooth v x) : Smooth (Speissegger.Scalar.residual t v s h) x :=
  (hv.sub (ht.const_mul (s x.1))).sub_const (h x.1)

theorem speed_residual (ht : Smooth t x) (hv : Smooth v x) (w : Plane) :
    speed (residual t v s h) x w = speed v x w-s x.1*speed t x w :=
  speed_of_path (Smooth.residual s h ht hv) (((hv.deriv w).sub ((ht.deriv w).const_mul (s x.1))).sub_const (h x.1))

theorem Realized.residual (ht : Realized U t) (hv : Realized U v) : Realized U (Speissegger.Scalar.residual t v s h) := by
  let a := fun y : Plane × Plane => y.1.2-y.2.1*y.1.1-y.2.2
  have ha (w) : AnalyticAt ℝ a w :=
    ((analyticAt_snd.comp analyticAt_fst).sub ((analyticAt_fst.comp analyticAt_snd).mul
      (analyticAt_fst.comp analyticAt_fst))).sub (analyticAt_snd.comp analyticAt_snd)
  have hc : Bridge.Formula univ a := (Bridge.Code.first.snd.sub (Bridge.Code.second.fst.mul Bridge.Code.first.fst)).sub Bridge.Code.second.snd
  exact ((ht.pair hv).pair (Realized.parameter U (fun p => (s p,h p)) )).map hc ha

theorem LocalFrame.residual (H : LocalFrame 𝒱 U t v b) (hs : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth v x) :
    LocalFrame 𝒱 U t (Speissegger.Scalar.residual t v s h) b := by
  refine ⟨H.clock,Realized.residual s h H.clock H.state,H.vertical,H.inc,?_⟩
  filter_upwards [H.cross,hs] with x h' hs
  obtain ⟨w,h₁,h₂⟩ := h'
  exact ⟨w,h₁,by rw [speed_residual s h hs.1 hs.2,h₁,mul_zero,sub_zero]; exact h₂⟩

namespace Sheet
variable (A : Sheet 𝒱 U)

def slopeAt : ℚ := -A.l/A.k
def intercept (a : 𝒱.Index) := -Real.log (A.B a)/A.k
def deviation := residual A.t A.v (fun _ => (A.slopeAt:ℝ)) A.intercept

theorem log_price (h : A.k ≠ 0) : ∀ᶠ x in U.tested, (A.k:ℝ)*A.deviation x = Real.log (A.price x) := by
  have hk : (A.k:ℝ) ≠ 0 := by exact_mod_cast h
  filter_upwards [A.positive] with x hx
  rw [price,Real.log_mul hx.ne' (Real.exp_ne_zero _),Real.log_exp]
  simp only [deviation,residual,slopeAt,intercept,Rat.cast_div,Rat.cast_neg]
  field_simp; ring

theorem price_eq (h : A.k ≠ 0) : ∀ᶠ x in U.tested, A.price x = Real.exp ((A.k:ℝ)*A.deviation x) := by
  filter_upwards [A.log_price h,A.price_pos] with x he hp
  rw [he,Real.exp_log hp]

theorem deviation_limit (h : A.k ≠ 0) {l : ℝ} (hl : 0 < l) (hp : Tendsto A.price U.tested (𝓝 l)) :
    Tendsto A.deviation U.tested (𝓝 (Real.log l/A.k)) := by
  have hk : (A.k:ℝ) ≠ 0 := by exact_mod_cast h
  refine (((Real.continuousAt_log hl.ne').tendsto.comp hp).div_const (A.k:ℝ)).congr' ?_
  filter_upwards [A.log_price h] with x he
  simp only [Function.comp_apply,← he,mul_div_cancel_left₀ _ hk]

end Sheet
end Speissegger.Scalar
end

/-!
# The annulus at comparable gain

Subtracting the leading affine logarithmic state leaves
a bounded variable. The limiting profile field is an
exponential minus a constant, with nonzero derivative.
-/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar.Sheet
open Diagonal Dulac

variable {𝒱 : System} {U : Generic 𝒱.Index} (A : Sheet 𝒱 U)

def repr (a : 𝒱.Index) := Collect.initial A.r A.β A.slopeAt (A.a a) (A.intercept a)
def times := Collect.exponents A.r A.β A.slopeAt

def kernel (w : Space (Space A.Q.X A.n) A.n × ℝ) :=
  Real.exp ((A.k:ℝ)*w.2)*A.f (Collect.recover A.β w) - (A.slopeAt:ℝ)

theorem reg_kernel (y : ℝ) : AnalyticAt ℝ A.kernel (((A.point,0),0),y) :=
  ((analyticAt_const.mul analyticAt_snd).rexp'.mul
    (A.analytic.comp_of_eq (Collect.analytic_recover A.β _) (Collect.anchor ..))).sub analyticAt_const

theorem simple_kernel (hk : A.k ≠ 0) (y : ℝ) : Root.slope A.kernel (((A.point,0),0),y) ≠ 0 := by
  have he : (fun z => A.kernel (((A.point,0),0),z)) =
      fun z => Real.exp ((A.k:ℝ)*z)*A.f (A.point,0)-(A.slopeAt:ℝ) := by ext; simp [kernel,Collect.anchor]
  have hd := (((((hasDerivAt_id' y).const_mul (A.k:ℝ)).exp).mul_const (A.f (A.point,0))).sub_const (A.slopeAt:ℝ)).deriv
  unfold Root.slope
  rw [he,hd,mul_one]
  exact mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (by exact_mod_cast hk)) A.active

theorem collect (x) : Damping.arg A.times A.repr A.t x =
    Collect.extract A.r A.β A.slopeAt (Collect.slide A.β (A.current x) (-A.deviation x)) :=
  Collect.gather _ _ _ _ _ _ _ _ rfl

theorem comparable (hk : A.k ≠ 0) {l : ℝ} (hl : 0 < l) (hp : Tendsto A.price U.tested (𝓝 l)) : covered 𝒱 U := by
  have hs := A.deviation_limit hk hl hp
  have hF : LocalFrame 𝒱 U A.t A.deviation A.dir := A.frame.residual _ _ A.smooth
  have hL : Tendsto (Damping.arg A.times A.repr A.t) U.tested (𝓝 ((A.point,0),0)) :=
    (Collect.limit A.r A.β A.slopeAt A.limit hs).congr' (.of_forall fun x => (A.collect x).symm)
  refine hF.unweighted (Collect.nonzero A.r A.β A.slopeAt) hL hs ?_ ?_ (A.reg_kernel _) (.inr (A.simple_kernel hk _))
  · exact A.smooth.mono fun _ h => ⟨h.1,Smooth.residual _ _ h.1 h.2⟩
  filter_upwards [A.motion,A.price_eq hk,A.smooth] with x h he hs
  change speed A.deviation x _ = A.kernel (Damping.arg A.times A.repr A.t x,A.deviation x)*_
  rw [kernel,collect,Collect.recover_slide,← he]
  change speed A.v x _ = A.price x*A.f (A.current x)*speed A.t x _ at h
  unfold deviation
  rw [speed_residual _ _ hs.1 hs.2,h]
  ring

end Speissegger.Scalar.Sheet
end

/-! # Bounding endpoint displacement by a signed monotone primitive -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac

variable {α : Type} {V : Plane → Plane} {S : Set Plane} {p : α} {x y : Plane} {f g : Point α → ℝ}

theorem run_compare (hr : Surface.Runs V S x y)
    (he : ∀ z ∈ S, Smooth f (p,z) ∧ Smooth g (p,z) ∧ speed f (p,z) (V z) ≤ speed g (p,z) (V z)) :
    f (p,y)-f (p,x) ≤ g (p,y)-g (p,x) := by
  obtain ⟨T,γ,hT,rfl,rfl,hγ⟩ := hr
  let h := fun t => g (p,γ t)-f (p,γ t)
  have hh (t) (ht : t ∈ Icc 0 T) : ∃ a, 0 ≤ a ∧ HasDerivAt h a t := by
    obtain ⟨hv,hw⟩ := hγ t ht
    obtain ⟨hf,hg,hs⟩ := he _ hw
    exact ⟨_,sub_nonneg.mpr hs,(hg.hasFDerivAt.comp_hasDerivAt t hv).sub (hf.hasFDerivAt.comp_hasDerivAt t hv)⟩
  have hm : MonotoneOn h (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hh t ht).choose_spec.2.continuousAt.continuousWithinAt)
    (fun t ht => (hh t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun t ht => by obtain ⟨a,ha,he⟩ := hh t (interior_subset ht); rw [he.deriv]; exact ha)
  have he := hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  unfold h at he
  linarith

theorem run_variation (hr : Surface.Runs V S x y)
    (he : ∀ z ∈ S, Smooth f (p,z) ∧ Smooth g (p,z) ∧ |speed f (p,z) (V z)| ≤ speed g (p,z) (V z)) :
    |f (p,y)-f (p,x)| ≤ g (p,y)-g (p,x) := by
  have hp := run_compare hr (fun u hu => ⟨(he u hu).1,(he u hu).2.1,(le_abs_self _).trans (he u hu).2.2⟩)
  have hn : -f (p,y) - -f (p,x) ≤ g (p,y)-g (p,x) := by
    refine run_compare (f := fun x => -f x) hr fun u hu => ?_
    obtain ⟨hf,hg,hh⟩ := he u hu
    refine ⟨hf.neg,hg,?_⟩
    have h : speed (fun x => -f x) (p,u) (V u) = -speed f (p,u) (V u) :=
      speed_of_path hf.neg (hf.deriv (V u)).neg
    rw [h]
    exact (neg_le_abs _).trans hh
  exact abs_le.mpr ⟨by linarith,hp⟩

variable {𝒱 : System} {U : Generic 𝒱.Index} (A : Sheet 𝒱 U)

namespace Sheet

theorem price_deriv {x : Point 𝒱.Index} (ht : Smooth A.t x) (hv : Smooth A.v x) :
    Smooth A.price x ∧ ∀ v, speed A.price x v =
      A.price x*((A.l:ℝ)*speed A.t x v+(A.k:ℝ)*speed A.v x v) := by
  have hs : Smooth A.price x :=
    ((ht.const_mul (A.l:ℝ)).add (hv.const_mul (A.k:ℝ))).exp.const_mul (A.B x.1)
  refine ⟨hs,fun v => speed_of_path hs ?_⟩
  have h := (((ht.deriv v).const_mul (A.l:ℝ)).add ((hv.deriv v).const_mul (A.k:ℝ))).exp.const_mul (A.B x.1)
  exact h.congr_deriv (by simp [path_zero,mul_assoc,price])

theorem primitive (hl : A.l ≠ 0) (hp : Tendsto A.price U.tested (𝓝 0)) :
    ∃ g : Reading 𝒱, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested, Smooth A.v x ∧ Smooth g x ∧
      |speed A.v x (oriented A.dir (𝒱.V x.1) x.2)| ≤ speed g x (oriented A.dir (𝒱.V x.1) x.2) := by
  have hn : (A.l:ℝ) ≠ 0 := by exact_mod_cast hl
  let c := (|A.f (A.point,0)|+1)/(A.l:ℝ)
  let g := fun x => c*A.price x
  have hg : Tendsto g U.tested (𝓝 0) := by simpa only [mul_zero] using hp.const_mul c
  have hs : Tendsto A.ratio U.tested (𝓝 0) := by
    have h := hp.mul A.unit_limit
    rw [zero_mul] at h
    exact h
  have ha := ((hs.const_mul (A.k:ℝ)).const_add (A.l:ℝ)).const_mul c
  have he : |A.f (A.point,0)| < c*((A.l:ℝ)+(A.k:ℝ)*0) := by simp [c,hn]
  have hm := A.unit_limit.abs.eventually_lt ha he
  refine ⟨g,hg,?_⟩
  filter_upwards [A.smooth,A.slope A.dir,A.frame.inc,A.price_pos,hm] with x hd hv ht hp hf
  let v := oriented A.dir (𝒱.V x.1) x.2
  obtain ⟨ha,hb⟩ := A.price_deriv hd.1 hd.2
  have he : Smooth g x := ha.const_mul c
  have hr : speed g x v = c*speed A.price x v := speed_of_path he ((ha.deriv v).const_mul c)
  refine ⟨hd.2,he,?_⟩
  rw [hr,hb,hv,abs_mul,abs_of_pos ht,ratio,abs_mul,abs_of_pos hp]
  have h := mul_le_mul_of_nonneg_left hf.le (mul_nonneg hp.le ht.le)
  simp only [Function.comp_apply,ratio] at h
  convert h using 1 <;> ring

end Sheet
end Speissegger.Scalar
end
