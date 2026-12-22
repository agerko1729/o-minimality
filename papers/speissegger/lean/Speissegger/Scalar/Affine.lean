/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneAffine, SceneAffineLabel)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields analytic on the square. -/
module

public import Speissegger.Scalar.Comparison
public import Hilbert16.Interior.SceneLineData

@[expose] public section

/-! # Passages with a positive affine speed parameter and vanishing residual -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Interior.Scene.Affine
namespace Speissegger.Scalar.Affine
open Dulac Diagonal TwoClock

variable {Q : Type} {m n : ℕ}

theorem slide_zero (u : Fin m → ℚ) (β : Fin n → ℚ) (x : W Q m n) : slide u β x 0 = x := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;> simp [slide,monomials]

theorem near_anchor [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {p : Q} {O : Domain Q} (ho : p ∈ O.U) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    ∀ᶠ w : W Q m n in 𝓝 ((p,0),0), w.1.1 ∈ O.U ∧ ‖w.1.2‖ < d ∧ ‖w.2‖ < δ := by
  have h := (tendsto_id : Tendsto id (𝓝 (((p,0),0) : W Q m n)) (𝓝 (((p,0),0) : W Q m n)))
  exact (h.fst_nhds.fst_nhds.eventually (O.isOpen.mem_nhds ho)).and
    ((h.fst_nhds.snd_nhds.norm.eventually_lt_const (by simpa using hd)).and
     (h.snd_nhds.norm.eventually_lt_const (by simpa using hδ)))

variable (𝒱 : System) (U : Generic 𝒱.Index)

structure Data where
  t : Reading 𝒱
  v : Reading 𝒱
  b : Bool
  frame : LocalFrame 𝒱 U t v b
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth v x
  Q : FiniteSpace
  m : ℕ
  n : ℕ
  a : 𝒱.Index → W Q.X m n
  u : Fin m → ℚ
  r : Fin n → ℚ
  β : Fin n → ℚ
  p : Q.X
  limit : Tendsto (fun x => current u r β (a x.1) (t x) (v x)) U.tested (𝓝 ((p,0),0))
  σ : ℝ
  c : 𝒱.Index → ℝ
  l : ℝ
  positive : ∀ᶠ x in U.tested, 0 < c x.1
  speed_limit : Tendsto (fun x => c x.1) U.tested (𝓝 l)
  active : σ ≠ 0
  slow : ∀ i, u i ≠ 0
  quick : ∀ i, (r i:ℝ)+(β i:ℝ)*σ*l ≠ 0
  F : W Q.X m n → ℝ
  analytic : AnalyticAt ℝ F ((p,0),0)
  motion : ∀ᶠ x in U.tested,
    let w := current u r β (a x.1) (t x) (v x)
    speed v x ((𝒱.V x.1) x.2) = (σ*c x.1+(F w-F (reset w)))*speed t x ((𝒱.V x.1) x.2)

namespace Data
variable {𝒱 U} (A : Data 𝒱 U)

def C := cone A.u A.r A.β A.σ A.l A.quick
def atPoint (x : Point 𝒱.Index) := current A.u A.r A.β (A.a x.1) (A.t x) (A.v x)
def err (x : Point 𝒱.Index) := A.F (A.atPoint x)-A.F (reset (A.atPoint x))
def angle (p : 𝒱.Index) := A.σ*A.c p
def dev := residual A.t A.v A.angle 0
def w (x : Point 𝒱.Index) := oriented A.b (𝒱.V x.1) x.2

theorem error_limit : Tendsto A.err U.tested (𝓝 0) := by
  have h := A.analytic.continuousAt.tendsto
  have hr := (h.comp A.limit).sub (h.comp (A.limit.fst_nhds.prodMk_nhds tendsto_const_nhds))
  rw [sub_self] at hr
  exact hr

theorem relation : ∀ᶠ x in U.tested, speed A.v x (A.w x) = (A.angle x.1+A.err x)*speed A.t x (A.w x) :=
  A.motion.mono fun _ h => orient_speed h A.b

theorem dev_speed : ∀ᶠ x in U.tested, Smooth A.dev x ∧ speed A.dev x (A.w x) = A.err x*speed A.t x (A.w x) := by
  filter_upwards [A.smooth,A.relation] with x hs he
  refine ⟨Smooth.residual _ _ hs.1 hs.2,?_⟩
  rw [dev,speed_residual _ _ hs.1 hs.2,he]
  ring

theorem primitive {M : ℝ} (he : ∀ᶠ x in U.tested, |A.err x| ≤ M*‖(A.atPoint x).2‖) :
    ∃ g : Reading 𝒱, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested, Smooth A.dev x ∧ Smooth g x ∧
      |speed A.dev x (A.w x)| ≤ speed g x (A.w x) := by
  let z := fun x => speed A.t x (A.w x)
  have h := (A.speed_limit.const_mul A.σ).add A.error_limit
  rw [add_zero] at h
  have hv (i) : ∃ l : ℝ, l ≠ 0 ∧ Tendsto
      (fun x => ((A.r i:ℝ)*speed A.t x (A.w x)+(A.β i:ℝ)*speed A.v x (A.w x))/z x) U.tested (𝓝 l) := by
    refine ⟨_,A.quick i,?_⟩
    have hh := (h.const_mul (A.β i:ℝ)).const_add (A.r i:ℝ)
    rw [← mul_assoc] at hh
    refine hh.congr' ?_
    filter_upwards [A.relation,A.frame.inc] with x hx hz
    rw [hx,eq_div_iff (show z x ≠ 0 from hz.ne')]
    unfold angle z
    ring
  obtain ⟨g,hg,hb⟩ := fast_primitive A.r A.β A.a A.t A.v A.limit.snd_nhds
    ((A.smooth.and A.frame.inc).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩) hv M
  refine ⟨g,hg,?_⟩
  filter_upwards [hb,he,A.dev_speed,A.frame.inc] with x hb he hs hi
  refine ⟨hs.1,hb.1,?_⟩
  rw [hs.2,abs_mul,abs_of_pos (show 0 < speed A.t x (A.w x) from hi)]
  exact (mul_le_mul_of_nonneg_right he hi.le).trans hb.2

end Data
end Speissegger.Scalar.Affine
end

/-! # Uniform margins at both ends of a two-clock passage -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Interior.Scene.Affine
namespace Speissegger.Scalar.Affine
open Bridge (Formula Code)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {m n : ℕ}

theorem formula_args (u : Fin m → ℚ) (β : Fin n → ℚ) :
    Formula univ (fun w : (W Q m n × ℝ) × ℝ => args u β w.1.1 w.1.2 w.2) :=
  ((Code.first.fst.fst.pair .second).map (Damping.formula_monomials u)).pair
    (((Code.first.fst.pair .second).map (Damping.formula_monomials β)).snd.pair Code.first.snd)

end Speissegger.Scalar.Affine

open Hilbert16.Interior.Scene.Affine
namespace Speissegger.Scalar.Affine.Data
open Dulac Diagonal TwoClock

variable {𝒱 : System} {U : Generic 𝒱.Index} (A : Data 𝒱 U)

abbrev Param := W A.Q.X A.m A.n × ℝ
def target (x : 𝒱.Index) : A.Param := (A.a x,A.c x)
abbrev Kit (K : Set A.Q.X) (h ρ : ℝ) :=
  Envelope (Affine.kernel A.u A.β A.F) (TwoClock.working K h) ρ ρ A.C.envelope

variable {O : Domain A.Q.X} {K : Set A.Q.X} {h ρ : ℝ} (G : A.Kit K h ρ)

theorem bound (ho : A.p ∈ O.U) (hk : O.U ⊆ K) (hd : 0 < h) :
    ∀ᶠ x in U.tested, |A.err x| ≤ G.C*‖(A.atPoint x).2‖ := by
  filter_upwards [A.limit.eventually (near_anchor ho hd G.radius)] with x hx
  let y := A.atPoint x
  have hr := G.bound y.1 ⟨hk hx.1,mem_closedBall_zero_iff.mpr hx.2.1.le⟩ y.2 hx.2.2.le 0
    (by simpa using G.radius.le)
  simp only [Affine.kernel,slide_zero] at hr
  exact hr

def good (O : Domain A.Q.X) (x : Point 𝒱.Index) (v : ℝ) :=
  let b := view A.C (args A.u A.β (A.a x.1) (A.c x.1) v) (A.t x)
  b.1.1 ∈ O.U ∧ ‖b.1.2‖ < h ∧ ‖b.2‖ < G.cap

theorem near (ho : A.p ∈ O.U) (hd : 0 < h) :
    ∃ δ > 0, ∀ᶠ x in U.tested, ∀ v, |A.dev x-v| < δ → A.good G O x v := by
  let p : W A.Q.X A.m A.n := ((A.p,0),0)
  have hs := (analytic_slide A.u A.β (p,0)).continuousAt.tendsto
  rw [slide_zero] at hs
  obtain ⟨δ,hδ,he⟩ := uniform_near (hs.eventually (near_anchor ho hd G.pos))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [A.limit.eventually he] with x hx v hv
  have hh := hx (v-A.dev x) (by rwa [abs_sub_comm])
  have he : slide A.u A.β (A.atPoint x) (v-A.dev x) = view A.C (args A.u A.β (A.a x.1) (A.c x.1) v) (A.t x) := by
    rw [atPoint,current_slide,C,fields]
    simp only [dev,residual,angle,Pi.zero_apply,sub_zero]
    congr 1; ring
  unfold good
  rw [← he]
  exact hh

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hk : O.U ⊆ K) (hd : 0 < h) (D : Frame P) (g : P →L[ℝ] A.Param)

def label : TwoClock.Label P A.Q.X A.m A.n where
  C := A.C
  f := Affine.kernel A.u A.β A.F
  O := O
  K := K
  sub := hk
  d := h
  ρ := ρ
  R := ρ
  G := G
  pos := hd
  D := D.centered
  g w := args A.u A.β (g w.1).1 (g w.1).2 (D.z w)
  analytic _ h := (analytic_args A.u A.β _).comp
    (((g.analyticAt _).comp analyticAt_fst).prod (D.analytic_z _ ((mem_both _ _ _).mp h).1))

theorem test {a : 𝒱.Index} {p : P} {S : Set Plane} {x y : Plane}
    (hq : g p = A.target a) (hR : D.Regular p (oriented A.b (𝒱.V a)) S) (hF : OnFrame 𝒱 A.t A.dev D p a S)
    (he : ∀ u ∈ S, speed A.dev (a,u) (A.w (a,u)) = A.err (a,u)*speed A.t (a,u) (A.w (a,u)))
    (hx : x ∈ S) (hy : y ∈ S) (hc : A.C.slopes (A.c a))
    (h₁ : A.good G O (a,x) (A.dev (a,x))) (h₂ : A.good G O (a,y) (A.dev (a,x))) :
    (Entry.two (A.label G hk hd D g)).test p (oriented A.b (𝒱.V a)) S x y := by
  let L := A.label G hk hd D g
  have hg (u) (hu : u ∈ S) : L.g (p,u) = args A.u A.β (A.a a) (A.c a) (A.dev (a,u)) := by
    change args A.u A.β (g p).1 (g p).2 (D.state p u) = _
    rw [hq,hF.state _ hu]; rfl
  have ht (w u) (hu : u ∈ S) : L.D.time (p,w) u = A.t (a,u) := hF.time _ hu
  have hs (w) (hw : w ∈ S) (u) (hu : u ∈ S) : L.D.state (p,w) u = A.dev (a,u)-A.dev (a,w) :=
    congrArg₂ (·-·) (hF.state _ hu) (hF.state _ hw)
  have hv (u s) : L.C.velocity L.f (args A.u A.β (A.a a) (A.c a) s) (A.t (a,u)) (A.dev (a,u)-s) =
      A.err (a,u) := by
    simp only [dev,residual,angle,Pi.zero_apply,sub_zero]
    exact Affine.field_eq _ _ _ _ _ A.quick _ _ _ _ _ _
  have hrel : L.Relation p (oriented A.b (𝒱.V a)) S := by
    refine fun w hw => ⟨hR.centered hw,fun u hu _ => ?_⟩
    rw [hg w hw,ht w u hu,hs w hw u hu,hv]
    change fderiv ℝ (D.centered.state (p,w)) u _ = _*D.speed _ _ _
    rw [Frame.center_derivative,Frame.speed,hF.dt _ hu,hF.dz _ hu]
    exact he u hu
  have small (u) (hu : u ∈ S) (hs : A.good G O (a,u) (A.dev (a,x))) : L.Small p x u := by
    unfold Label.Small
    rw [hg x hx,ht _ _ hu]
    exact hs.2
  refine ⟨hrel,?_,?_,small _ hx h₁,small _ hy h₂,?_⟩
  · rw [hg _ hx]; exact h₁.1
  · rw [hg _ hx]; exact hc
  rw [hs _ hx _ hx,sub_self,abs_zero]
  exact G.pos

theorem pure_cone : Bridge.pure A.C := by
  intro i
  have h := slow_rate A.u A.σ i 0
  have k := slow_rate A.u A.σ i 1
  simp only [mul_zero,add_zero] at h
  simp only [h,mul_one,zero_add] at k
  exact ⟨h,k.symm ▸ abs_pos.mpr (mul_ne_zero (show (A.u i:ℝ) ≠ 0 by exact_mod_cast A.slow i) A.active)⟩

theorem lattice : Bridge.lattice A.C := by
  have h (q : ℚ) (b : Bool) : Bridge.rational (rate b (q:ℝ)) := by
    cases b
    · exact ⟨q,rfl⟩
    exact ⟨-q,by simp [Interior.rate]⟩
  have k (q : ℚ) (b : Bool) : Bridge.rational (rate b ((q:ℝ)*A.σ)/|A.σ|) := by
    rcases lt_or_gt_of_ne A.active with hn|hp
    · rw [abs_of_neg hn,show rate b ((q:ℝ)*A.σ)/(-A.σ) = rate b ((-q:ℚ):ℝ) by
        cases b <;> simp [Interior.rate,div_neg_eq_neg_div,neg_div,A.active]]
      exact h _ _
    rw [abs_of_pos hp,show rate b ((q:ℝ)*A.σ)/A.σ = rate b (q:ℝ) by
      cases b <;> simp [Interior.rate,neg_div,A.active]]
    exact h _ _
  exact ⟨|A.σ|,abs_pos.mpr A.active,fun _ => k _ _,fun _ => ⟨h _ _,k _ _⟩⟩

include A in
theorem covered : Speissegger.Scalar.covered 𝒱 U := by
  intro M hM
  obtain ⟨O,K,h,ρ,G,ho,hO,hk,hd,hC⟩ := hM.two A.Q A.C A.pure_cone A.lattice (analytic_kernel A.u A.β A.analytic)
  obtain ⟨δ,hδ,he⟩ := A.near G ho hd
  obtain ⟨v,hv,hr⟩ := A.primitive (A.bound G ho hk hd)
  have hh := hv.abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by simpa using half_pos hδ)
  have hc := A.positive.mp (A.speed_limit.eventually (neighborhood A.u A.r A.β A.σ A.l A.quick A.slow A.active))
  have hF : LocalFrame 𝒱 U A.t A.dev A.b := A.frame.residual _ _ A.smooth
  refine hF.cover A.target ((A.dev_speed.and hc).and (he.and (hh.and hr))) fun P D g hD =>
    ⟨.two A.Q A.m A.n (A.label G hk hd D g),Bridge.two _ hD.centered
      (((Bridge.Code.first.apply g).pair hD.center_input).map (formula_args A.u A.β)) hO hC,?_⟩
  intro a p S hq hR hF he x y hr
  have hx := he _ hr.start
  have hy := he _ hr.stop
  have hb := run_variation hr (fun u hu => (he u hu).2.2.2)
  have ht : |A.dev (a,y)-A.dev (a,x)| < δ := by
    linarith [(abs_lt.mp hx.2.2.1).1,(abs_lt.mp hy.2.2.1).2]
  exact A.test G hk hd D g hq hR hF (fun u hu => (he u hu).1.1.2) hr.start hr.stop hx.1.2
    (hx.2.1 _ (by simpa using hδ)) (hy.2.1 _ ht)

end Speissegger.Scalar.Affine.Data
end
