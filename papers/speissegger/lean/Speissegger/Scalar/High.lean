/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneHigh, SceneHighLabel, SceneHighCorrection)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields analytic on the square. -/
module

public import Speissegger.Scalar.Actions
public import Speissegger.Scalar.Split
public import Hilbert16.Interior.SceneHighLists
public import Hilbert16.Interior.SceneActionDomain

@[expose] public section

/-! # Variation bounds in action time by signed fast profiles -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Interior.Scene.High
namespace Speissegger.Scalar.High
open Dulac Diagonal Hilbert16.Interior.Scene.Affine
variable (𝒱 : System) (U : Generic 𝒱.Index)

structure Data where
  t : Reading 𝒱
  w : Reading 𝒱
  b : Bool
  frame : LocalFrame 𝒱 U w t b
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth w x
  Q : FiniteSpace
  m : ℕ
  n : ℕ
  a : 𝒱.Index → W Q.X m n
  u : Fin m → ℚ
  r : Fin n → ℚ
  β : Fin n → ℚ
  p : Q.X
  limit : Tendsto (fun x => current u r β (a x.1) (t x) (Real.log (w x))) U.tested (𝓝 ((p,0),0))
  e : Bool
  γ : 𝒱.Index → ℝ
  pos : ∀ᶠ x in U.tested, 0 < w x
  high : Tendsto (fun x => (w x)⁻¹) U.tested (𝓝 0)
  small : Tendsto (fun x => γ x.1/w x) U.tested (𝓝 0)
  slow : ∀ i, u i ≠ 0
  quick : ∀ i, r i ≠ 0
  F : W Q.X m n → ℝ
  analytic : AnalyticAt ℝ F ((p,0),0)
  motion : ∀ᶠ x in U.tested,
    let y := current u r β (a x.1) (t x) (Real.log (w x))
    speed t x ((𝒱.V x.1) x.2) = (sign e*(1+γ x.1/w x)+(F y-F (reset y)))*speed w x ((𝒱.V x.1) x.2)

namespace Data
variable {𝒱 U} (A : Data 𝒱 U)

def atPoint (x : Point 𝒱.Index) := current A.u A.r A.β (A.a x.1) (A.t x) (Real.log (A.w x))
def err (x : Point 𝒱.Index) := A.F (A.atPoint x)-A.F (reset (A.atPoint x))
def angle (x : Point 𝒱.Index) := sign A.e*(1+A.γ x.1/A.w x)
def dev (x : Point 𝒱.Index) := A.t x-base A.e (A.γ x.1) (A.w x)
def V (x : Point 𝒱.Index) := oriented A.b (𝒱.V x.1) x.2
def log := Real.log ∘ A.w

theorem relation : ∀ᶠ x in U.tested, speed A.t x (A.V x) = (A.angle x+A.err x)*speed A.w x (A.V x) :=
  A.motion.mono fun _ h => orient_speed h A.b

theorem error_limit : Tendsto A.err U.tested (𝓝 0) := by
  have h := A.analytic.continuousAt.tendsto
  have hr := (h.comp A.limit).sub (h.comp (A.limit.fst_nhds.prodMk_nhds tendsto_const_nhds))
  rw [sub_self] at hr
  exact hr

theorem jacobian : ∀ᶠ x in U.tested, Smooth A.dev x ∧ Smooth A.log x ∧ ∀ v,
    speed A.dev x v = speed A.t x v-A.angle x*speed A.w x v ∧
    speed A.log x v = (A.w x)⁻¹*speed A.w x v := by
  filter_upwards [A.smooth,A.pos] with x hs hp
  have ha : Smooth A.log x := hs.2.log hp.ne'
  have hb : Smooth A.dev x := hs.1.sub ((hs.2.add (ha.const_mul (A.γ x.1))).const_mul (sign A.e))
  refine ⟨hb,ha,fun v => ?_⟩
  have he : speed A.log x v = (A.w x)⁻¹*speed A.w x v :=
    hs.2.change (f := fun _ => Real.log) (Real.hasDerivAt_log hp.ne')
  refine ⟨speed_of_path hb ?_,he⟩
  have ht := (hs.1.deriv v).sub (((hs.2.deriv v).add ((ha.deriv v).const_mul (A.γ x.1))).const_mul (sign A.e))
  exact ht.congr_deriv (by rw [he]; unfold angle; ring)

theorem dev_speed : ∀ᶠ x in U.tested, Smooth A.dev x ∧ speed A.dev x (A.V x) = A.err x*speed A.w x (A.V x) := by
  filter_upwards [A.jacobian,A.relation] with x hs he
  exact ⟨hs.1,by rw [(hs.2.2 _).1,he]; ring⟩

theorem centered : LocalFrame 𝒱 U A.w A.dev A.b := by
  have ha := A.frame.clock
  have hb := (A.frame.state.pair ha).pair ((Realized.parameter U A.γ).pair (ha.log A.pos))
  have hz : Realized U A.dev := hb.map (v := fun w : Plane × Plane => w.1.1-sign A.e*(w.1.2+w.2.1*w.2.2))
    (Bridge.Code.first.fst.sub ((Bridge.Code.const _).mul (Bridge.Code.first.snd.add (Bridge.Code.second.fst.mul Bridge.Code.second.snd))))
    fun _ => (analyticAt_fst.comp analyticAt_fst).sub (analyticAt_const.mul ((analyticAt_snd.comp analyticAt_fst).add
      ((analyticAt_fst.comp analyticAt_snd).mul (analyticAt_snd.comp analyticAt_snd))))
  refine ⟨ha,hz,A.frame.vertical,A.frame.inc,?_⟩
  filter_upwards [A.frame.cross,A.jacobian] with x hc hh
  obtain ⟨v,h₁,h₂⟩ := hc
  exact ⟨v,h₁,by rw [(hh.2.2 _).1,h₁,mul_zero,sub_zero]; exact h₂⟩

theorem primitive {M : ℝ} (he : ∀ᶠ x in U.tested, |A.err x| ≤ M*‖(A.atPoint x).2‖) :
    ∃ g : Reading 𝒱, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested, Smooth A.dev x ∧ Smooth g x ∧
      |speed A.dev x (A.V x)| ≤ speed g x (A.V x) := by
  let z := fun x => speed A.w x (A.V x)
  have h := ((A.small.const_add 1).const_mul (sign A.e)).add A.error_limit
  simp only [add_zero,mul_one] at h
  have hv (i) : ∃ l : ℝ, l ≠ 0 ∧ Tendsto
      (fun x => ((A.r i:ℝ)*speed A.t x (A.V x)+(A.β i:ℝ)*speed A.log x (A.V x))/z x) U.tested (𝓝 l) := by
    refine ⟨(A.r i:ℝ)*sign A.e,mul_ne_zero (by exact_mod_cast A.quick i) (Action.sign_nonzero _),?_⟩
    have hh := (h.const_mul (A.r i:ℝ)).add (A.high.const_mul (A.β i:ℝ))
    rw [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [A.relation,A.jacobian,A.frame.inc] with x hx he hz
    rw [hx,(he.2.2 _).2,eq_div_iff (show z x ≠ 0 from hz.ne')]
    unfold angle z
    ring
  obtain ⟨g,hg,hb⟩ := fast_primitive A.r A.β A.a A.t A.log A.limit.snd_nhds
    ((A.smooth.and (A.jacobian.and A.frame.inc)).mono fun _ h => ⟨h.1.1,h.2.1.2.1,h.2.2⟩) hv M
  refine ⟨g,hg,?_⟩
  filter_upwards [hb,he,A.dev_speed,A.frame.inc] with x hb he hs hi
  refine ⟨hs.1,hb.1,?_⟩
  rw [hs.2,abs_mul,abs_of_pos (show 0 < speed A.w x (A.V x) from hi)]
  exact (mul_le_mul_of_nonneg_right he hi.le).trans hb.2

end Data
end Speissegger.Scalar.High
end

/-! # Uniform endpoint margins and independent annular transfer in action time -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Interior.Scene.High
namespace Speissegger.Scalar.High.Data
open Dulac Diagonal Hilbert16.Interior.Additive Hilbert16.Interior.Scene.Affine

variable {𝒱 : System} {U : Generic 𝒱.Index} (A : High.Data 𝒱 U)

abbrev Param := W A.Q.X A.m A.n × ℝ
def target (x : 𝒱.Index) : A.Param := (A.a x,A.γ x)
def S := profile A.u A.slow
def E := High.quick A.r A.e A.quick
def κ := weights A.β
abbrev Kit (K : Set A.Q.X) (h ρ : ℝ) :=
  Annulus.Kit (Affine.kernel 0 A.r A.F) K h ρ ρ A.S A.E A.κ

variable {O : Domain A.Q.X} {K : Set A.Q.X} {h ρ : ℝ} (G : A.Kit K h ρ)

theorem bound (ho : A.p ∈ O.U) (hk : O.U ⊆ K) :
    ∀ᶠ x in U.tested, |A.err x| ≤ G.G.C*‖(A.atPoint x).2‖ := by
  filter_upwards [A.limit.eventually (near_anchor ho G.slowPos G.G.radius)] with x hx
  let y := A.atPoint x
  have hr := G.G.bound y.1 ⟨hk hx.1,mem_closedBall_zero_iff.mpr hx.2.1.le⟩ y.2 hx.2.2.le 0
    (by simpa using G.G.radius.le)
  simp only [Affine.kernel,slide_zero] at hr
  exact hr

def good (O : Domain A.Q.X) (x : Point 𝒱.Index) (v : ℝ) :=
  let y := High.view A.u A.r A.β A.e A.slow A.quick (args 0 A.r (A.a x.1) (A.γ x.1) v) (A.w x)
  y.1.1 ∈ O.U ∧ ‖y.1.2‖ < (ListData.slow A.S).cap G.slowCap ∧
    ‖y.2‖ < (ListData.quick A.E A.κ).cap G.fastCap

theorem near (ho : A.p ∈ O.U) :
    ∃ δ > 0, ∀ᶠ x in U.tested, ∀ v, |A.dev x-v| < δ → A.good G O x v := by
  let p : W A.Q.X A.m A.n := ((A.p,0),0)
  have hs := (analytic_slide 0 A.r (p,0)).continuousAt.tendsto
  rw [slide_zero] at hs
  obtain ⟨δ,hδ,he⟩ := uniform_near (hs.eventually (near_anchor ho
    ((ListData.slow A.S).positive G.slow_pos) ((ListData.quick A.E A.κ).positive G.fast_pos)))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [A.limit.eventually he] with x hx v hv
  have hh := hx (v-A.dev x) (by rwa [abs_sub_comm])
  have he : slide 0 A.r (A.atPoint x) (v-A.dev x) =
      High.view A.u A.r A.β A.e A.slow A.quick (args 0 A.r (A.a x.1) (A.γ x.1) v) (A.w x) := by
    rw [atPoint,slide_first,High.fields,dev]
    congr 1; ring
  unfold good
  rw [← he]
  exact hh

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hk : O.U ⊆ K) (D : Frame P) (g : P →L[ℝ] A.Param)

def tilt : P →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp g

def label {a : ℝ} (ha : 0 < a) (hb : a < 1/2) : Annulus.Label P A.Q.X A.m A.n where
  S := A.S
  E := A.E
  β := A.κ
  f := Affine.kernel 0 A.r A.F
  O := O
  K := K
  sub := hk
  d := h
  ρ := ρ
  R := ρ
  A := G
  δ := a
  pos := ha
  small := hb.le
  D := (D.clamp (A.tilt g)).centered
  g w := args 0 A.r (g w.1).1 (g w.1).2 (D.z w)
  analytic _ h := (analytic_args 0 A.r _).comp
    (((g.analyticAt _).comp analyticAt_fst).prod ((D.clamp (A.tilt g)).analytic_z _ ((mem_both _ _ _).mp h).1))
  positive _ h := ((D.mem_clamp (A.tilt g) _).mp ((mem_both _ _ _).mp h).2).2.1
  detune _ h := ((D.mem_clamp (A.tilt g) _).mp ((mem_both _ _ _).mp h).2).2.2

theorem test {c : ℝ} (ha : 0 < c) (hb : c < 1/2) {a : 𝒱.Index} {p : P} {T : Set Plane} {x y : Plane}
    (hq : g p = A.target a) (hR : D.Regular p (oriented A.b (𝒱.V a)) T) (hF : OnFrame 𝒱 A.w A.dev D p a T)
    (he : ∀ u ∈ T, speed A.dev (a,u) (A.V (a,u)) = A.err (a,u)*speed A.w (a,u) (A.V (a,u)))
    (hx : x ∈ T) (hy : y ∈ T) (hc : ∀ u ∈ T, G.low < A.w (a,u) ∧ |A.γ a/A.w (a,u)| < c)
    (h₁ : A.good G O (a,x) (A.dev (a,x))) (h₂ : A.good G O (a,y) (A.dev (a,x))) :
    (Entry.annulus (A.label G hk D g ha hb)).test p (oriented A.b (𝒱.V a)) T x y := by
  let L := A.label G hk D g ha hb
  have hg (u) (hu : u ∈ T) : L.g (p,u) = args 0 A.r (A.a a) (A.γ a) (A.dev (a,u)) := by
    change args 0 A.r (g p).1 (g p).2 (D.state p u) = _
    rw [hq,hF.state _ hu]; rfl
  have ht (w u) (hu : u ∈ T) : L.D.time (p,w) u = A.w (a,u) := hF.time _ hu
  have hs (w) (hw : w ∈ T) (u) (hu : u ∈ T) : L.D.state (p,w) u = A.dev (a,u)-A.dev (a,w) :=
    congrArg₂ (·-·) (hF.state _ hu) (hF.state _ hw)
  have hv (u s) : Annulus.velocity L.S L.E L.β L.f (args 0 A.r (A.a a) (A.γ a) s) (A.w (a,u)) (A.dev (a,u)-s) =
      A.err (a,u) := High.field_eq _ _ _ _ A.slow A.quick _ _ _ _ _ _
  have hr : (D.clamp (A.tilt g)).Regular p (oriented A.b (𝒱.V a)) T := by
    refine hR.clamp _ fun u hu => ?_
    rw [hF.time _ hu,show A.tilt g p = A.γ a from congrArg Prod.snd hq]
    exact ⟨G.positive.trans (hc _ hu).1,(hc _ hu).2.trans hb⟩
  have hrel : L.Relation p (oriented A.b (𝒱.V a)) T := by
    refine fun w hw => ⟨hr.centered hw,fun u hu _ => ?_⟩
    rw [hg w hw,ht w u hu,hs w hw u hu,hv]
    change fderiv ℝ (D.centered.state (p,w)) u _ = _*D.speed _ _ _
    rw [Frame.center_derivative,Frame.speed,hF.dt _ hu,hF.dz _ hu]
    exact he u hu
  have small (u) (hu : u ∈ T) (hs : A.good G O (a,u) (A.dev (a,x))) : L.Small p x u := by
    unfold Annulus.Label.Small
    rw [hg x hx,ht _ _ hu]
    exact hs.2
  refine ⟨hrel,?_,?_,?_,small _ hx h₁,small _ hy h₂,?_⟩
  · rw [hg _ hx]; exact h₁.1
  · rw [ht _ _ hx]; exact (hc _ hx).1
  · rw [hg _ hx,ht _ _ hx]; exact (hc _ hx).2
  rw [hs _ hx _ hx,sub_self,abs_zero]
  exact G.G.pos

include A in
theorem covered : Speissegger.Scalar.covered 𝒱 U := by
  intro M hM
  obtain ⟨O,K,h,ρ,G,c,ho,hO,hk,ha,hb,hC⟩ := hM.annulus A.Q A.S A.E A.κ (profile_grid _ A.slow)
    (profile_grid _ (fun i => div_ne_zero (orient_ne (A.quick i) A.e) (by norm_num : (4:ℚ) ≠ 0))) (fun i => ⟨A.β i,rfl⟩) (analytic_kernel 0 A.r A.analytic)
  have hq := G.positive
  obtain ⟨δ,hδ,he⟩ := A.near G ho
  obtain ⟨v,hv,hr⟩ := A.primitive (A.bound G ho hk)
  have hh := hv.abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by simpa using half_pos hδ)
  have hc : ∀ᶠ x in U.tested, G.low < A.w x ∧ |A.γ x.1/A.w x| < c := by
    filter_upwards [A.pos,A.high.eventually_lt_const (inv_pos.mpr hq),
      A.small.abs.eventually_lt_const (show |(0:ℝ)| < c by simpa using ha)] with x hp hi hd
    exact ⟨(inv_lt_inv₀ hp hq).mp hi,hd⟩
  refine A.centered.cover A.target ((A.dev_speed.and hc).and (he.and (hh.and hr))) fun P D g hD =>
    ⟨.annulus A.Q A.m A.n (A.label G hk D g ha hb),Bridge.annulus _ (hD.clamp (A.tilt g)).centered
      (((Bridge.Code.first.apply g).pair (hD.clamp (A.tilt g)).center_input).map (formula_args 0 A.r)) hO hC,?_⟩
  intro a p T hq hR hF he x y hr
  have hx := he _ hr.start
  have hy := he _ hr.stop
  have hv := run_variation hr (fun u hu => (he u hu).2.2.2)
  have ht : |A.dev (a,y)-A.dev (a,x)| < δ := by
    linarith [(abs_lt.mp hx.2.2.1).1,(abs_lt.mp hy.2.2.1).2]
  exact A.test G hk D g ha hb hq hR hF (fun u hu => (he u hu).1.1.2) hr.start hr.stop (fun u hu => (he u hu).1.2)
    (hx.2.1 _ (by simpa using hδ)) (hy.2.1 _ ht)

end Speissegger.Scalar.High.Data
end

/-! # From a diverging pure action to an additive fast residual -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar.Split
open Dulac Diagonal Hilbert16.Interior.Scene.Affine
variable {𝒱 : System} {U : Generic 𝒱.Index} (A : Sheet 𝒱 U)

abbrev D₁ := Correction (u A) (-A.k) (base A) A.point
def original (x : 𝒱.Index) := (target A x).1
abbrev Record (D : D₁ A) := Action.Data D U (original A) A.swap.B A.v

theorem reverse_gain (hl : A.l = 0) (x) : Action.gain (-A.k) A.swap.B A.v x = A.swap.price x := by
  change _ = A.swap.B x.1*Real.exp (((-A.k:ℚ):ℝ)*A.v x + ((-A.l:ℚ):ℝ)*A.t x)
  simp [Action.gain,hl]

variable (D : D₁ A)

theorem record (hl : A.l = 0) (hk : A.k ≠ 0) (ht : Tendsto A.price U.tested (𝓝 0)) :
    Nonempty (Record A D) := by
  refine Action.exists_data _ _ _ _ _ (neg_ne_zero.mpr hk) (pure_limit A) A.swap.positive (ht.congr' ?_)
  exact .of_forall fun x => by dsimp only; rw [reverse_gain A hl,A.swap_price,inv_inv]

variable (G : Record A D)

def high (w : Y A) := sign G.e*(1+D.ratio (recover A D w).1)/factor A D w

theorem analytic_high : AnalyticAt ℝ (high A D G) ((A.point,0),0) := by
  have hh := (Action.analytic_ratio D G.active).1
  have ha := hh.comp_of_eq (analyticAt_fst.comp (analytic_recover A D)) (by simp [anchor])
  have hn : factor A D ((A.point,0),0) ≠ 0 := by simp [factor,anchor,joined_zero,A.active]
  exact (analyticAt_const.mul (analyticAt_const.add ha)).div (analytic_factor A D) hn

theorem physical (x : Point 𝒱.Index) : Damping.arg (u A) (original A) A.v x = (current A x).1 :=
  pure A x

theorem high_motion (hl : A.l = 0) :
    ∀ᶠ x in U.tested, let y := shift A D (current A x)
      speed A.t x ((𝒱.V x.1) x.2) = (sign G.e*(1+G.ratio x)+(high A D G y-high A D G (reset y)))*
        speed G.w x ((𝒱.V x.1) x.2) := by
  have hf := (A.analytic.continuousAt.tendsto.comp (limit A).fst_nhds).eventually_ne A.active
  have hs := ActionData.speed_eq G (A.smooth.mono fun _ h => h.2)
  filter_upwards [G.detune,hs,hf,(limit A).fst_nhds.eventually D.near,A.swap.motion] with x he hs hn hh hm
  let y := shift A D (current A x)
  let v := (𝒱.V x.1) x.2
  rw [physical] at he hs
  have h₀ : high A D G (reset y) = sign G.e*(1+G.ratio x) := by
    unfold high y
    rw [factor_reset _ _ _ hh hn,div_one,reset_recover,undo _ _ _ hh,he]
    rfl
  have h₁ : high A D G y = sign G.e*(1+G.ratio x)/(A.f (A.current x)/A.f (current A x).1) := by
    unfold high y
    rw [factor_full _ _ _ hh,undo _ _ _ hh,he]
  change speed A.t x v = A.swap.price x*(A.f (joint A.β A.r (A.a x.1) (A.v x) (A.t x)))⁻¹*speed A.v x v at hm
  rw [joint_swap,← reverse_gain _ hl] at hm
  change speed A.t x v = (sign G.e*(1+G.ratio x)+(high A D G y-high A D G (reset y)))*speed G.w x v
  rw [h₀,show ∀ u v : ℝ, u+(v-u)=v by intros; ring,h₁,div_mul_eq_mul_div,hs,hm]
  change A.f (current A x).1 ≠ 0 at hn
  simp only [base,Sheet.current,div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

end Speissegger.Scalar.Split
end
