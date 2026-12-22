/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneTest, SceneLimited, SceneUnit, SceneSimple, SceneUnweighted)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields analytic on the square. -/
module

public import Speissegger.Scalar.Charts
public import Hilbert16.Interior.SceneKernel
public import Hilbert16.Interior.SceneStraight
public import Hilbert16.Interior.SceneGain

@[expose] public section

/-! # Sufficient local conditions for genuine box and root labels -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {𝒱 : System} {n : ℕ}
  {U : Generic 𝒱.Index} {t z : Point 𝒱.Index → ℝ} {b : Bool}

def argument (B : Box Q n) (q : 𝒱.Index → Box.Params Q n) (t z : Point 𝒱.Index → ℝ)
    (x : Point 𝒱.Index) : KernelArg Q n := ((q x.1).1,B.X (q x.1) (t x),z x)

omit [FiniteDimensional ℝ Q] in
theorem near_input {p : Q} {O : Domain Q} (ho : p ∈ O.U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w : KernelArg Q n in 𝓝 (p,0,0), w.1 ∈ O.U ∧ ‖w.2.1‖ < δ ∧ |w.2.2| < δ := by
  have ha : ContinuousAt (fun w : KernelArg Q n => ‖w.2.1‖) (p,0,0) := by fun_prop
  have hb : ContinuousAt (fun w : KernelArg Q n => |w.2.2|) (p,0,0) := by fun_prop
  exact (continuousAt_fst.tendsto.eventually (O.isOpen.mem_nhds ho)).and
    ((ha.tendsto.eventually_lt_const (by simpa using hδ)).and
    (hb.tendsto.eventually_lt_const (by simpa using hδ)))

theorem local_margin {X : Type} [TopologicalSpace X] {f : X → ℝ} {p : X}
    (h : ContinuousAt f p) (hn : f p ≠ 0) :
    ∃ m σ : ℝ, 0 < m ∧ |σ| = 1 ∧ ∀ᶠ x in 𝓝 p, m ≤ σ*f x := by
  rcases lt_or_gt_of_ne hn with h₀|h₀
  · refine ⟨-f p/2,-1,by linarith,by norm_num,?_⟩
    filter_upwards [h.tendsto.eventually_lt_const (show f p < f p/2 by linarith)] with x hx
    linarith
  refine ⟨f p/2,1,by linarith,by norm_num,?_⟩
  filter_upwards [h.tendsto.eventually_const_lt (half_lt_self h₀)] with x hx
  linarith

theorem LocalFrame.box (H : LocalFrame 𝒱 U t z b) (B : Box Q n) (q : 𝒱.Index → Box.Params Q n) {p : Q}
    (hr : Bridge.ordinary B) (ha : AnalyticAt ℝ B.f (p,0,0)) (hn : B.f (p,0,0) ≠ 0)
    (hl : Tendsto (argument B q t z) U.tested (𝓝 (p,0,0)))
    (hp : ∀ᶠ x in U.tested, 0 ≤ (q x.1).2.2)
    (he : ∀ᶠ x in U.tested, speed z x ((𝒱.V x.1) x.2) =
      B.gain (q x.1) (t x)*B.f (argument B q t z x)*speed t x ((𝒱.V x.1) x.2)) : covered 𝒱 U := by
  intro M hM
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hM.box (pack Q) B hr ha
  obtain ⟨m,σ,hm,hs,hL⟩ := local_margin ha.continuousAt hn
  let δ := min A.cap (m*Real.exp (-B.r)*A.cap/2)
  have hd : 0 < δ := lt_min A.pos (half_pos (mul_pos (mul_pos hm (Real.exp_pos _)) A.pos))
  have hh := hl.eventually ((near_input ho hd).and hL)
  refine H.cover q (he.and (hp.and hh)) fun P D g hD =>
    ⟨.box (pack Q) n B O K ρ ρ A D g,Bridge.box g A hD hO hC,?_⟩
  intro a p S hq hR hF hh x y hr
  let V := oriented b (𝒱.V a)
  have hid (u) (hu : u ∈ S) :
      ((g p).1,B.X (g p) (D.time p u),D.state p u) = argument B q t z (a,u) := by
    rw [hF.time _ hu,hF.state _ hu,hq]; rfl
  have hv : B.Relation D g p V S := by
    intro u hu
    rw [hid u hu,hF.time u hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1 b
  have hi (u) (hu : u ∈ S) :
      (g p).1 ∈ O.U ∧ ‖B.X (g p) (D.time p u)‖ < δ ∧ |D.state p u| < δ := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact (hh u hu).2.2.1
  have hδ : δ ≤ A.cap := min_le_left ..
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  have hb : 0 ≤ (g p).2.2 := by rw [hq]; exact (hh _ hr.start).2.1
  have hu : B.Unit D g p S m σ := by
    intro u hu
    rw [hid u hu]
    exact (hh u hu).2.2.2
  have hxy : |D.state p y-D.state p x| < m*Real.exp (-B.r)*A.cap :=
    (abs_sub _ _).trans_lt (by have hh : δ ≤ m*Real.exp (-B.r)*A.cap/2 := min_le_right ..; linarith [hx.2.2,hy.2.2])
  exact ⟨hR,hv,fun u hu => ((hi u hu).2.2.le.trans hδ).trans A.small,hx.1,hb,hx.2.1.trans_le hδ,
    hy.2.1.trans_le hδ,hx.2.2.trans_le hδ,m,σ,hs,hm,hu,hxy⟩

theorem LocalFrame.root (H : LocalFrame 𝒱 U t z b) (B : Damped Q n) (q : 𝒱.Index → Box.Params Q n) {p : Q}
    (hr : Bridge.ordinary B.toBox) (ha : AnalyticAt ℝ B.f (p,0,0)) (hu : AnalyticAt ℝ B.unit (p,0)) (hv : 0 < B.unit (p,0))
    (hl : Tendsto (argument B.toBox q t z) U.tested (𝓝 (p,0,0)))
    (hp : ∀ᶠ x in U.tested, 0 < (q x.1).2.2)
    (hb : B.weighted = false)
    (he : ∀ᶠ x in U.tested, speed z x ((𝒱.V x.1) x.2) =
      B.velocity (q x.1) (t x) (z x)*speed t x ((𝒱.V x.1) x.2)) : covered 𝒱 U := by
  intro M hM
  let J : Domain Plane := Domain.whole
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hM.root (pack Q) B hb hr ha hu hv
  have hh := hl.eventually (near_input ho A.pos)
  refine H.cover q (he.and (hp.and hh)) fun P D g hD =>
    ⟨.root (pack Q) n B O K ρ ρ A J D g,Bridge.root g A hD hO Bridge.Margins.whole hC,?_⟩
  intro a p S hq hR hF hh x y hr
  let V := oriented b (𝒱.V a)
  have hv : B.Relation D g p V S := by
    intro u hu
    rw [hF.time u hu,hF.state u hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1 b
  have hi (u) (hu : u ∈ S) :
      (g p).1 ∈ O.U ∧ ‖B.toBox.X (g p) (D.time p u)‖ < A.cap ∧ |D.state p u| < A.cap := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact (hh u hu).2.2
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  have hb : 0 < (g p).2.2 := by rw [hq]; exact (hh _ hr.start).2.1
  exact ⟨hR,hv,fun u hu => (hi u hu).2.2.le.trans A.small,hx.1,hb,hx.2.1,hy.2.1,hx.2.2,mem_univ _⟩

end Speissegger.Scalar
end

/-!
# Limited gains with a nonzero time exponent

The integrated absolute gain equals the absolute change of gain
divided by the exponent magnitude. Consequently a small range of
gain values suffices even when the limiting kernel vanishes.
-/

noncomputable section
open Set Filter Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {𝒱 : System} {n : ℕ}
  {U : Generic 𝒱.Index} {t z : Point 𝒱.Index → ℝ} {b : Bool}

theorem LocalFrame.limited (H : LocalFrame 𝒱 U t z b) (B : Box Q n) (q : 𝒱.Index → Box.Params Q n) {p : Q}
    (hr : Bridge.ordinary B) (ha : AnalyticAt ℝ B.f (p,0,0)) (hn : 0 < B.r)
    (hl : Tendsto (argument B q t z) U.tested (𝓝 (p,0,0))) {L : ℝ}
    (hp : Tendsto (fun x => B.gain (q x.1) (t x)) U.tested (𝓝 L))
    (he : ∀ᶠ x in U.tested, speed z x ((𝒱.V x.1) x.2) =
      B.gain (q x.1) (t x)*B.f (argument B q t z x)*speed t x ((𝒱.V x.1) x.2)) : covered 𝒱 U := by
  intro M hM
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hM.box (pack Q) B hr ha
  let δ := Real.exp (-B.r)*A.cap*B.r/2
  have hd : 0 < δ := half_pos (mul_pos (mul_pos (Real.exp_pos _) A.pos) hn)
  have hg := (hp.sub_const L).abs.eventually_lt_const (show |L-L| < δ by simpa using hd)
  have hh := hl.eventually (near_input ho A.pos)
  refine H.cover q (he.and (hg.and hh)) fun P D g hD => ?_
  let J : Box.Label P.X Q n := ⟨B,O,K,ρ,ρ,A,D.ignore,fun s => g s.1,fun _ _ => (g.analyticAt _).comp analyticAt_fst⟩
  refine ⟨.small (pack Q) n J,Bridge.small J hD.ignore (Bridge.Code.first.apply g) hO hC,?_⟩
  intro a p S hq hR hF hh x y hr
  let V := oriented b (𝒱.V a)
  have hv : J.Relation p V S := by
    refine fun w _ => ⟨hR.ignore w,fun u hu _ => ?_⟩
    change fderiv ℝ (D.state p) u (V u) = B.gain (g p) (D.time p u) *
      B.f ((g p).1,B.X (g p) (D.time p u),D.state p u)*D.speed p V u
    rw [hF.time _ hu,hF.state _ hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1 b
  have hi (u) (hu : u ∈ S) :
      |B.gain (g p) (D.time p u)-L| < δ ∧
      (g p).1 ∈ O.U ∧ ‖B.X (g p) (D.time p u)‖ < A.cap ∧ |D.state p u| < A.cap := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact (hh u hu).2
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  refine ⟨hv,hx.2.1,?_,hx.2.2.1,hy.2.2.1,hx.2.2.2⟩
  have hu := hR.positive hr
  change 0 < D.time p y-D.time p x at hu
  change B.Gains (D.time p y-D.time p x) (B.amount (g p) (D.time p x,D.time p y)) A.cap
  apply B.gains_of_charge hu.le
  rw [B.charge_gain hn _ (sub_nonneg.mp hu.le),div_lt_iff₀ hn]
  have ht := abs_sub_le (B.gain (g p) (D.time p y)) L (B.gain (g p) (D.time p x))
  rw [abs_sub_comm L] at ht
  exact ht.trans_lt ((add_lt_add hy.1 hx.1).trans_eq (add_halves _))

end Speissegger.Scalar
end

/-! # Regular nonzero limiting fields produce actual passage rules -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac Diagonal

variable {𝒱 : System} {U : Generic 𝒱.Index} {t z : Point 𝒱.Index → ℝ} {b : Bool}

theorem speed_sub (x : Point 𝒱.Index) (v : Plane) (u : ℝ) :
    speed (fun w => z w-u) x v = speed z x v := by unfold speed; rw [fderiv_sub_const]

theorem LocalFrame.shift (H : LocalFrame 𝒱 U t z b) (u : ℝ) :
    LocalFrame 𝒱 U t (fun x => z x-u) b := by
  refine ⟨H.clock,H.state.map (v := fun z : ℝ => z-u) (Bridge.Code.var.sub (.const u)) (fun _ => analyticAt_id.sub analyticAt_const),
    H.vertical,H.inc,?_⟩
  filter_upwards [H.cross] with x h
  obtain ⟨v,hv,hw⟩ := h
  exact ⟨v,hv,by rw [speed_sub]; exact hw⟩


end Speissegger.Scalar
end

/-! # Damped terminal labels at simple roots with constant gain -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Diagonal Dulac

variable {𝒱 : System} {U : Generic 𝒱.Index} {t z : Point 𝒱.Index → ℝ}

namespace Damping
open Hilbert16.Interior.Scene.Damping
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
  (D : Root.Normal r l f p y) {a : 𝒱.Index → Space Q n} {b : Bool}
  (H : LocalFrame 𝒱 U t z b) (hl : Tendsto (arg r a t) U.tested (𝓝 (p,0)))
  (hs : Tendsto z U.tested (𝓝 y)) (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)

def flip (e b : Bool) := if e then b else !b

theorem flipped (e b : Bool) (x : Point 𝒱.Index) :
    speed t x (oriented (flip e b) (𝒱.V x.1) x.2) = sign e*speed t x (oriented b (𝒱.V x.1) x.2) := by
  cases e <;> cases b <;> simp [flip,oriented,speed_neg,sign]

include H hl hs ht in
theorem frame (e : Bool) : LocalFrame 𝒱 U (time D e a t) (state D a t z) (flip e b) := by
  have hg := hl.prodMk_nhds hs
  have ha := hg.eventually D.near
  refine ⟨represent_time D e H.clock hl,represent_state D H.clock H.state hl hs,H.vertical,?_,?_⟩
  · filter_upwards [ha,ht,H.inc] with x h hh hp
    rw [dt D e hh.1 h.regular,flipped]
    cases e <;> simpa [sign] using mul_pos h.regular.positive hp
  filter_upwards [ha,ht,H.cross,hg.eventually (change_cross D.root)] with x h hh hv he
  exact cross D e hh.1 hh.2 h hv he

include H hl hs ht D in
theorem cover (hr : ∀ i, r i ≠ 0) {B : 𝒱.Index → ℝ} (hp : ∀ᶠ x in U.tested, 0 < B x.1)
    (h : l = 0)
    (he : ∀ᶠ x in U.tested, speed z x ((𝒱.V x.1) x.2) =
      (B x.1*Real.exp ((l:ℝ)*t x))*f (arg r a t x,z x)*speed t x ((𝒱.V x.1) x.2)) : covered 𝒱 U := by
  obtain ⟨e,h₀⟩ := orientation D
  obtain ⟨R,hR⟩ := invariant_at D.clock
  let q := fun x => ((a x).1,(a x).2,amount e l (B x) (R (a x)))
  let F := damp D hr e
  let T := time D e a t
  let Z := state D a t z
  have hc : ∀ᶠ x in U.tested, D.clock.invariant 1 (a x.1) (t x) = R (a x.1) :=
    (hl.eventually hR).mono fun x h => h (a x.1) (t x) rfl
  have hk := (hl.prodMk_nhds hs).eventually D.near
  have hm : ∀ᶠ x in U.tested, 0 < (q x.1).2.2 := by
    have hd := ((D.clock.analytic_unit.continuousAt.tendsto.comp hl).const_mul (-sign e)).eventually_const_lt h₀
    filter_upwards [hc,hp,hd] with x hc hp hd
    change 0 < amount e l (B x.1) (R (a x.1))
    rw [amount,ite_eq_left h,← hc,zero_invariant D h]
    exact mul_pos hp hd
  have hz : Tendsto Z U.tested (𝓝 0) := by
    rw [← change_anchor D.root]
    exact D.root.hψ.continuousAt.tendsto.comp (hl.prodMk_nhds hs)
  have hw := (analytic_warp r D.clock.analytic_g).continuousAt.tendsto.comp hl
  rw [warp_zero] at hw
  have hi : Tendsto (argument F.toBox q T Z) U.tested (𝓝 (p,0,0)) := by
    refine (hw.fst_nhds.prodMk_nhds (hw.snd_nhds.prodMk_nhds hz)).congr' (.of_forall fun x => ?_)
    exact Prod.ext rfl (Prod.ext (input D hr e (a x.1) _ (t x)).symm rfl)
  have hb : F.weighted = false := by simp [F,damp,box,h,orient]
  refine (frame D H hl hs ht e).root F q (box_grid _ (fun i => orient_ne (hr i) e) (orient e l) (force D e)) (analytic_force D e) (analytic_unit D e) (unit_positive D e h₀) hi hm hb ?_
  filter_upwards [hk,hc,ht,he,hl.fst_nhds.eventually D.zero] with x h hc ht he hz
  change speed Z x _ = (damp D hr e).velocity ((a x.1).1,(a x.1).2,amount e l (B x.1) (R (a x.1)))
    (clock D e (a x.1) (t x)) (Z x)*speed T x _
  rw [velocity D hr e _ _ _ _ _ h.regular hc (hz (Z x) 0).2]
  exact relation D e ht.1 ht.2 h _ he

end Damping

end Speissegger.Scalar
end

/-! # Uniform terminal labeling for regular unweighted scalar boxes -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac Diagonal

variable {𝒱 : System} {U : Generic 𝒱.Index} {t z : Point 𝒱.Index → ℝ} {b : Bool}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {n : ℕ} {p : Q} {y : ℝ} {r : Fin n → ℚ} {a : 𝒱.Index → Space Q n}
  {f : Space Q n × ℝ → ℝ}

theorem LocalFrame.unweighted (H : LocalFrame 𝒱 U t z b) (hr : ∀ i, r i ≠ 0)
    (hl : Tendsto (Scene.Damping.arg r a t) U.tested (𝓝 (p,0))) (hs : Tendsto z U.tested (𝓝 y))
    (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
    (he : ∀ᶠ x in U.tested, speed z x ((𝒱.V x.1) x.2) = f (Scene.Damping.arg r a t x,z x)*speed t x ((𝒱.V x.1) x.2))
    (ha : AnalyticAt ℝ f ((p,0),y)) (hv : f ((p,0),y) ≠ 0 ∨ Root.slope f ((p,0),y) ≠ 0) :
    covered 𝒱 U := by
  by_cases h : f ((p,0),y) = 0
  · obtain ⟨D⟩ := Root.normalize r 0 ha h (hv.resolve_left (not_not.mpr h))
    refine Damping.cover D H hl hs ht hr (B := fun _ => 1) (.of_forall fun _ => zero_lt_one) rfl ?_
    simpa only [Rat.cast_zero,zero_mul,Real.exp_zero,one_mul] using he
  let v := fun w : KernelArg Q n => ((w.1,w.2.1),w.2.2+y)
  let F := Scene.box r hr 0 (f ∘ v)
  let q := fun u => ((a u).1,(a u).2,(1:ℝ))
  let w := fun x => z x-y
  have hv : AnalyticAt ℝ v (p,0,0) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
      ((analyticAt_snd.comp analyticAt_snd).add analyticAt_const)
  have ha' : AnalyticAt ℝ F.f (p,0,0) := ha.comp_of_eq hv (by simp [v])
  have hh (x) : argument F q t w x =
      ((Scene.Damping.arg r a t x).1,(Scene.Damping.arg r a t x).2,w x) :=
    Prod.ext rfl (Prod.ext (box_X _ _ _ _ (a x.1) _ _) rfl)
  have hz : Tendsto w U.tested (𝓝 0) := by simpa only [sub_self] using hs.sub_const y
  have hi : Tendsto (argument F q t w) U.tested (𝓝 (p,0,0)) :=
    (hl.fst_nhds.prodMk_nhds (hl.snd_nhds.prodMk_nhds hz)).congr' (.of_forall fun x => (hh x).symm)
  have hn : F.f (p,0,0) ≠ 0 := by simpa only [F,Scene.box,v,Function.comp_apply,zero_add] using h
  refine (H.shift y).box F q (box_grid r hr 0 (f ∘ v)) ha' hn hi (.of_forall fun _ => zero_le_one) ?_
  filter_upwards [he] with x hx
  change speed w x _ = F.gain _ _ * F.f (argument F q t w x) * _
  have hg : F.gain (q x.1) (t x) = 1 := by
    have he := box_gain r hr 0 (f ∘ v) (a x.1) 1 (t x)
    simpa only [Rat.cast_zero,zero_mul,Real.exp_zero,one_mul] using he
  rw [hg,hh,one_mul]
  simpa only [F,Scene.box,v,Function.comp_apply,Prod.mk.eta,w,sub_add_cancel,speed_sub] using hx

end Speissegger.Scalar
end
