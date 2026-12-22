/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneSplit, SceneSplitCorrection, SceneFlat)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields analytic on the square. -/
module

public import Speissegger.Scalar.Affine
public import Hilbert16.Interior.SceneAttach

@[expose] public section

/-!
# Separating pure state profiles from mixed profiles

Use zero amplitudes in unused slots, so a fixed dimension
works on both sides of the split.
-/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar.Split
open Dulac Diagonal Hilbert16.Interior.Scene.Affine

variable {𝒱 : System} {U : Generic 𝒱.Index} (A : Sheet 𝒱 U)

abbrev S := Space A.Q.X A.n
abbrev Y := W A.Q.X A.n A.n
def u (i : Fin A.n) := if A.r i = 0 then A.β i else 1
def r (i : Fin A.n) := if A.r i = 0 then 1 else A.r i
def β (i : Fin A.n) := if A.r i = 0 then 0 else A.β i

theorem slow (i) : u A i ≠ 0 := by
  by_cases h : A.r i = 0 <;> simp [u,h]
  exact (A.powers i).resolve_left (not_not.mpr h)

theorem quick {l : ℝ} (h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*l ≠ 0) (i) :
    (r A i:ℝ)+(β A i:ℝ)*l ≠ 0 := by
  by_cases he : A.r i = 0
  · simp [r,β,he]
  simpa [r,β,he] using h i he

def split (a : S A) : Y A :=
  ((a.1,fun i => if A.r i = 0 then a.2 i else 0),fun i => if A.r i = 0 then 0 else a.2 i)
def join (a : Y A) : S A := (a.1.1,a.1.2+a.2)
def target (p : 𝒱.Index) := split A (A.a p)
def current (x : Point 𝒱.Index) := split A (A.current x)

theorem joined (a : S A) : join A (split A a) = a := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases h : A.r i = 0 <;> simp [join,split,h]

theorem analytic_join (a : Y A) : AnalyticAt ℝ (join A) a :=
  (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).add analyticAt_snd)

theorem joined_zero (a : S A) : join A (a,0) = a := by simp [join]

theorem fields (a : S A) (t v : ℝ) :
    Affine.current (u A) (r A) (β A) (split A a) t v = split A (joint A.r A.β a t v) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    by_cases h : A.r i = 0 <;> simp [Affine.current,u,r,β,split,monomials,joint,h]

theorem atPoint (x : Point 𝒱.Index) :
    Affine.current (u A) (r A) (β A) (target A x.1) (A.t x) (A.v x) = current A x :=
  fields A _ _ _

theorem pure (x : Point 𝒱.Index) : monomials (u A) (target A x.1).1 (A.v x) = (current A x).1 :=
  congrArg Prod.fst (atPoint A x)

theorem limit : Tendsto (current A) U.tested (𝓝 ((A.point,0),0)) := by
  have h : Continuous (split A) := by
    refine (continuous_fst.prodMk (continuous_pi fun i => ?_)).prodMk (continuous_pi fun i => ?_) <;>
      split <;> fun_prop
  have hh := h.continuousAt.tendsto.comp A.limit
  have he : split A (A.point,0) = ((A.point,0),0) := by
    refine Prod.ext (Prod.ext rfl (funext fun _ => ?_)) (funext fun _ => ?_) <;> simp [split]
  rw [he] at hh
  exact hh

variable {l : ℚ} {b : S A → ℝ} (D : Correction (u A) l b A.point)

def shift (w : Y A) := slide (u A) (β A) w (D.g w.1)
def recover (w : Y A) := slide (u A) (β A) w (-D.g (D.inv w.1))
def time (x : Point 𝒱.Index) := D.time (target A x.1).1 (A.v x)

theorem analytic_recover : AnalyticAt ℝ (recover A D) ((A.point,0),0) :=
  (analytic_slide _ _ _).comp (analyticAt_id.prod
    ((D.analytic_g.comp_of_eq D.analytic_inv D.anchor).comp_of_eq analyticAt_fst rfl).neg)

theorem anchor : recover A D ((A.point,0),0) = ((A.point,0),0) := slide_anchor .. 

theorem undo (w : Y A) (h : D.At w.1) : recover A D (shift A D w) = w := by
  unfold recover
  rw [show (shift A D w).1 = warp (u A) D.g w.1 from rfl,h.left]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    simp [shift,slide,monomials,mul_assoc,← Real.exp_add]

theorem reset_recover (w : Y A) : recover A D (reset w) = reset (recover A D w) :=
  slide_reset (u A) (β A) w (-D.g (D.inv w.1))

theorem shift_limit : Tendsto (fun x => shift A D (current A x)) U.tested (𝓝 ((A.point,0),0)) := by
  have h : AnalyticAt ℝ (shift A D) ((A.point,0),0) :=
    (analytic_slide _ _ _).comp (analyticAt_id.prod (D.analytic_g.comp_of_eq analyticAt_fst rfl))
  have ht := h.continuousAt.tendsto.comp (limit A)
  rw [show shift A D ((A.point,0),0) = ((A.point,0),0) from slide_anchor ..] at ht
  exact ht

theorem shifted (x : Point 𝒱.Index) :
    Affine.current (u A) (r A) (β A) (target A x.1) (A.t x) (time A D x) = shift A D (current A x) := by
  unfold time Correction.time shift
  rw [pure,← current_slide,atPoint]

end Speissegger.Scalar.Split
end

/-! # Corrected pure-profile coordinate, Jacobian and residual quotient -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar.Split
open Dulac Diagonal Hilbert16.Interior.Scene.Affine

variable {𝒱 : System} {U : Generic 𝒱.Index} (A : Sheet 𝒱 U)
  {l : ℚ} {b : S A → ℝ} (D : Correction (u A) l b A.point)

theorem pure_limit : Tendsto (fun x => monomials (u A) (target A x.1).1 (A.v x)) U.tested (𝓝 (A.point,0)) :=
  (limit A).fst_nhds.congr' (.of_forall fun x => (pure A x).symm)

theorem represent : Realized U (time A D) :=
  (A.frame.state.pair ((Damping.represent_arg (a := fun x => (target A x).1) A.frame.state).compact
    (pure_limit A) D.analytic_g)).map
      (v := fun w : ℝ × ℝ => w.1+w.2) (Bridge.Code.first.add .second) fun _ => analyticAt_fst.add analyticAt_snd

theorem jacobian : ∀ᶠ x in U.tested, Smooth (time A D) x ∧
    0 < D.rate (current A x).1 ∧ ∀ v, speed (time A D) x v = D.rate (current A x).1*speed A.v x v := by
  filter_upwards [A.smooth,(pure_limit A).eventually D.near] with x hs hh
  have hm := D.time_deriv hh
  rw [← pure]
  exact ⟨hm.differentiableAt.comp x.2 (f := fun y => A.v (x.1,y)) hs.2,hh.positive,
    fun _ => hs.2.change (f := fun z => D.time (target A z).1) hm⟩

theorem frame : LocalFrame 𝒱 U A.t (time A D) A.dir := by
  refine ⟨A.frame.clock,represent A D,A.frame.vertical,A.frame.inc,?_⟩
  filter_upwards [A.frame.cross,jacobian A D] with x h he
  obtain ⟨v,hv,hw⟩ := h
  exact ⟨v,hv,by rw [he.2.2]; exact mul_ne_zero he.2.1.ne' hw⟩

def factor (w : Y A) := A.f (join A (recover A D w))/A.f (recover A D w).1

theorem analytic_factor : AnalyticAt ℝ (factor A D) ((A.point,0),0) := by
  have h := analytic_recover A D
  refine (A.analytic.comp_of_eq ((analytic_join A _).comp h) ?_).div
    (A.analytic.comp_of_eq (analyticAt_fst.comp h) ?_) ?_
  · simp only [Function.comp_apply,anchor,joined_zero]
  · simp only [anchor]
  simpa only [Function.comp_apply,anchor] using A.active

theorem factor_full (x : Point 𝒱.Index) (h : D.At (current A x).1) :
    factor A D (shift A D (current A x)) = A.f (A.current x)/A.f (current A x).1 := by
  rw [factor,undo _ _ _ h,current,joined]

theorem factor_reset (x : Point 𝒱.Index) (h : D.At (current A x).1) (hn : A.f (current A x).1 ≠ 0) :
    factor A D (reset (shift A D (current A x))) = 1 := by
  rw [factor,reset_recover,undo _ _ _ h,reset,joined_zero,div_self hn]

end Speissegger.Scalar.Split
end

/-!
# Flat annular slopes away from mixed resonances

This includes an arbitrarily small slope. Reparametrize
the vertical coordinate by the pure-state reciprocal.
-/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac Diagonal
variable {𝒱 : System} {U : Generic 𝒱.Index} (A : Sheet 𝒱 U)

theorem Sheet.flat_price (hl : A.l = 0) (hk : A.k = 0) (x) : A.price x = A.B x.1 := by
  simp [price,hl,hk]

namespace Split
open Hilbert16.Interior.Scene.Affine

def base (w : S A) := (A.f w)⁻¹
abbrev D₀ := Correction (u A) 0 (base A) A.point
def σ := A.f (A.point,0)

theorem invariant₀ (D : D₀ A) :
    ∃ R : 𝒱.Index → ℝ, Tendsto (fun x => R x.1) U.tested (𝓝 (σ A)⁻¹) ∧
      ∀ᶠ x in U.tested, R x.1 = D.unit (current A x).1 := by
  obtain ⟨R,hr⟩ := invariant_at D
  have he : ∀ᶠ x in U.tested, R (target A x.1).1 = D.unit (current A x).1 := by
    filter_upwards [(limit A).fst_nhds.eventually hr] with x hx
    rw [← hx _ _ (pure A x)]
    simp [Correction.invariant,Correction.unit,divisor,pure]
  have ht := D.analytic_unit.continuousAt.tendsto.comp (limit A).fst_nhds
  have hh : D.unit (A.point,0) = (σ A)⁻¹ := by
    simpa [Correction.unit,divisor,base,σ] using D.origin.self_of_nhds.1.symm
  rw [hh] at ht
  exact ⟨fun p => R (target A p).1,ht.congr' (he.mono fun _ h => h.symm),he⟩

theorem velocity (D : D₀ A) {R : 𝒱.Index → ℝ}
    (hl : A.l = 0) (hk : A.k = 0)
    (he : ∀ᶠ x in U.tested, R x.1 = D.unit (current A x).1) :
    ∀ᶠ x in U.tested, let w := shift A D (current A x)
      factor A D (reset w) = 1 ∧ speed (time A D) x ((𝒱.V x.1) x.2) =
      (A.B x.1/R x.1)*factor A D w*speed A.t x ((𝒱.V x.1) x.2) := by
  have hf := (A.analytic.continuousAt.tendsto.comp (limit A).fst_nhds).eventually_ne A.active
  filter_upwards [he,hf,(limit A).fst_nhds.eventually D.near,A.motion,jacobian A D] with x he hf hs hm hd
  refine ⟨factor_reset A D x hs hf,?_⟩
  change speed A.v x _ = A.price x*A.f (A.current x)*speed A.t x _ at hm
  have h := hs.factor
  rw [← he] at h
  have hh := hs.nonzero
  rw [← he] at hh
  have h₀ : D.rate (current A x).1 = (A.f (current A x).1)⁻¹/R x.1 :=
    (eq_div_iff hh).mpr ((mul_comm ..).trans h.symm)
  rw [hd.2.2,hm,A.flat_price hl hk,factor_full A D x hs,h₀]
  ring

theorem affine {l : ℝ} (hl : A.l = 0) (hk : A.k = 0) (ht : Tendsto A.price U.tested (𝓝 l))
    (h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*(σ A*l) ≠ 0) : Nonempty (Speissegger.Scalar.Affine.Data 𝒱 U) := by
  obtain ⟨D⟩ : Nonempty (D₀ A) := Diagonal.correction _ _ (A.analytic.inv A.active) (inv_ne_zero A.active)
  obtain ⟨R,hR,he⟩ := invariant₀ A D
  have hn : σ A ≠ 0 := A.active
  let b := fun p => A.B p/R p
  let c := fun p => b p/σ A
  have hm (p) : σ A*c p = b p := by unfold c; field_simp
  have hB := ht.congr' (.of_forall (A.flat_price hl hk))
  have hb : Tendsto (fun x => b x.1) U.tested (𝓝 (σ A*l)) := by
    convert hB.div hR (inv_ne_zero hn) using 1
    simp [mul_comm]
  have hc : Tendsto (fun x => c x.1) U.tested (𝓝 l) := by
    simpa [hn] using hb.div_const (σ A)
  have hp : ∀ᶠ x in U.tested, 0 < c x.1 := by
    have hh : 0 < (σ A)⁻¹*σ A := by simp [hn]
    filter_upwards [A.positive,(hR.mul_const (σ A)).eventually_const_lt hh] with x ha hr
    unfold c b
    rw [div_div]
    exact div_pos ha hr
  let a := fun p => attach (target A p) (b p)
  have hval (x) : Affine.current (u A) (r A) (β A) (a x.1) (A.t x) (time A D x) =
      attach (shift A D (current A x)) (b x.1) := by rw [show a x.1 = _ from rfl,attach_current,shifted]
  refine ⟨⟨A.t,time A D,A.dir,frame A D,(A.smooth.and (jacobian A D)).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
    pack (A.Q.X × ℝ),A.n,A.n,a,u A,r A,β A,(A.point,σ A*l),
    (attach_limit (shift_limit A D) hb).congr' (.of_forall fun x => (hval x).symm),
    σ A,c,l,hp,hc,hn,slow A,?_,linked (factor A D),analytic_linked (analytic_factor A D),?_⟩⟩
  · intro i; rw [mul_assoc]; exact quick A h i
  filter_upwards [velocity A D hl hk he] with x hx
  dsimp only [pack]
  rw [hval x,hm]
  let w := shift A D (current A x)
  change speed (time A D) x _ = (b x.1+(b x.1*factor A D w-b x.1*factor A D (reset w)))*_
  rw [hx.1,hx.2]
  unfold b w
  ring

end Split

theorem Sheet.flat {l : ℝ} (hl : A.l = 0) (hk : A.k = 0) (ht : Tendsto A.price U.tested (𝓝 l))
    (h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*(A.f (A.point,0)*l) ≠ 0) : covered 𝒱 U :=
  (Split.affine A hl hk ht h).some.covered

theorem Sheet.flat_small (hl : A.l = 0) (hk : A.k = 0) (ht : Tendsto A.price U.tested (𝓝 0)) : covered 𝒱 U :=
  A.flat hl hk ht (by simp)

end Speissegger.Scalar
end
