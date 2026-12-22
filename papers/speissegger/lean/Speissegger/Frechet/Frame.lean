module

public import Speissegger.Frechet.Flow
public import Speissegger.Frechet.Split

@[expose] public section

/-! # Translation and isotropic rescaling of the phase chart -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet

set_option autoImplicit false

structure Frame where
  center : Plane
  radius : ℝ
  pos : 0 < radius

namespace Frame

variable (F : Frame) {A : Type}

def out (z : Plane) := F.radius • z + F.center
def inv (z : Plane) := F.radius⁻¹ • (z-F.center)

def model (V : A × Plane → Plane) (w : A × Plane) :=
  F.radius⁻¹ • V (w.1,F.out w.2)

theorem out_inv (z : Plane) : F.out (F.inv z) = z := by
  rw [out,inv,smul_inv_smul₀ F.pos.ne',sub_add_cancel]

theorem inv_out (z : Plane) : F.inv (F.out z) = z := by
  rw [inv,out,add_sub_cancel_right,inv_smul_smul₀ F.pos.ne']

theorem dist_out (z : Plane) : dist (F.out z) F.center = F.radius * ‖z‖ := by
  rw [dist_eq_norm,out,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg F.pos.le]

theorem out_ball (z : Plane) (r : ℝ) :
    F.out z ∈ Metric.ball F.center r ↔ z ∈ Metric.ball 0 (r/F.radius) := by
  rw [Metric.mem_ball,F.dist_out,mem_ball_zero_iff,lt_div_iff₀ F.pos,mul_comm]

theorem out_unit (z : Plane) : F.out z ∈ Metric.ball F.center F.radius ↔ z ∈ Metric.ball 0 1 := by
  rw [F.out_ball,div_self F.pos.ne']

theorem out_closed (z : Plane) :
    F.out z ∈ Metric.closedBall F.center F.radius ↔ z ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall,F.dist_out,mem_closedBall_zero_iff]
  simpa only [mul_one] using (mul_le_mul_iff_right₀ F.pos : F.radius * ‖z‖ ≤ F.radius * 1 ↔ ‖z‖ ≤ 1)

theorem axis_model (V : A × Plane → Plane) (a : A) (z : Plane) (i : Bool) :
    Geometry.axis i (F.model V (a,z)) ≠ 0 ↔ Geometry.axis i (V (a,F.out z)) ≠ 0 := by
  rw [model,map_smul,smul_eq_mul,mul_ne_zero_iff]
  exact ⟨And.right,And.intro (inv_ne_zero F.pos.ne')⟩

variable {V : A × Plane → Plane} {a : A} {η : ℝ → Plane} {s t : ℝ}

theorem pull_deriv (h : HasDerivAt η (V (a,η t)) t) :
    HasDerivAt (F.inv ∘ η) (F.model V (a,F.inv (η t))) t := by
  rw [model,F.out_inv]
  exact (h.sub_const F.center).const_smul F.radius⁻¹

theorem push_deriv (h : HasDerivAt η (F.model V (a,η t)) t) :
    HasDerivAt (F.out ∘ η) (V (a,F.out (η t))) t := by
  have h' := (h.const_smul F.radius).add_const F.center
  rw [model,smul_inv_smul₀ F.pos.ne'] at h'
  exact h'

theorem pull_segment (h : Segment (field V a) univ η s t) :
    Segment (field (F.model V) a) univ (F.inv ∘ η) s t := by
  refine ⟨h.lt,fun _ hq => F.pull_deriv (h.deriv _ hq),?_,fun _ _ => mem_univ _⟩
  intro q hq
  change F.model V (a,F.inv (η q)) ≠ 0
  rw [model,F.out_inv]
  exact smul_ne_zero (inv_ne_zero F.pos.ne') (h.regular _ hq)

theorem push_split {n : ℕ} (h : Split (field (F.model V) a) (F.inv ∘ η) n s t) :
    Split (field V a) η n s t := by
  induction n generalizing s t with
  | zero =>
    obtain ⟨i,h⟩ := h
    refine ⟨i,fun q hq => ?_⟩
    have ht := (F.axis_model V a (F.inv (η q)) i).mp (h _ hq)
    rwa [F.out_inv] at ht
  | succ n ih =>
    rcases h with h | ⟨r,hr,h,k⟩
    · exact .inl (ih h)
    exact .inr ⟨r,hr,ih h,ih k⟩

def liftSet (K : Set (A × Plane)) := {w : A × Plane | (w.1,F.out w.2) ∈ K}

theorem mono_iff (K : Set (A × Plane)) (a : A) (x y : Plane) (i : Bool) :
    (a,x,y) ∈ Cone.mono V K (Geometry.axis i) ↔
      (a,F.inv x,F.inv y) ∈ Cone.mono (F.model V) (F.liftSet K) (Geometry.axis i) := by
  constructor
  · rintro ⟨t,η,ht,hx,hy,h⟩
    refine ⟨t,F.inv ∘ η,ht,congrArg _ hx,congrArg _ hy,fun q hq => ?_⟩
    obtain ⟨hd,hm,hi⟩ := h _ hq
    refine ⟨F.pull_deriv hd,?_,(F.axis_model V a _ i).mpr ?_⟩
    · change (a,F.out (F.inv (η q))) ∈ K
      rwa [F.out_inv]
    simpa only [Function.comp_apply,F.out_inv] using hi
  rintro ⟨t,η,ht,hx,hy,h⟩
  refine ⟨t,F.out ∘ η,ht,(congrArg _ hx).trans (F.out_inv x),(congrArg _ hy).trans (F.out_inv y),
    fun q hq => ?_⟩
  obtain ⟨hd,hm,hi⟩ := h _ hq
  exact ⟨F.push_deriv hd,hm,(F.axis_model V a _ i).mp hi⟩

theorem named_out : DefMap sourceAtoms univ F.out := ((DefMap.const _).smul DefMap.var).add (DefMap.const _)
theorem named_inv : DefMap sourceAtoms univ F.inv := (DefMap.const _).smul (DefMap.var.sub (DefMap.const _))

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {B : Set A}

theorem named_liftSet {K : Set (A × Plane)} (hk : Definable sourceAtoms K) :
    Definable sourceAtoms (F.liftSet K) :=
  (DefMap.var.fst.pair (DefMap.var.snd.map F.named_out)).test hk

omit [FiniteDimensional ℝ A] in
theorem model_analytic (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall F.center F.radius)) :
    AnalyticOnNhd ℝ (F.model V) (B ×ˢ Metric.closedBall (0 : Plane) 1) := by
  intro w hw
  have h₀ : AnalyticAt ℝ (fun _ : A × Plane => F.radius) w := analyticAt_const
  have h₁ : AnalyticAt ℝ (fun _ : A × Plane => F.radius⁻¹) w := analyticAt_const
  have h₂ : AnalyticAt ℝ (fun _ : A × Plane => F.center) w := analyticAt_const
  have hm : AnalyticAt ℝ (fun w : A × Plane => (w.1,F.out w.2)) w :=
    analyticAt_fst.prod ((h₀.smul analyticAt_snd).add h₂)
  exact h₁.smul ((ha (w.1,F.out w.2) ⟨hw.1,(F.out_closed _).mpr hw.2⟩).comp_of_eq hm rfl)

theorem rules (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall F.center F.radius)) :
    Rules V B (Metric.ball F.center F.radius) := by
  have hr := analytic_rules hB hb (F.model_analytic ha)
  refine ⟨hb,Itinerary.plane_ball _ _,fun a hab p hp => ?_,fun i U hU hs => ?_⟩
  · exact (ha (a,p) ⟨hab,Metric.ball_subset_closedBall hp⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hh := hr.mono i (F.liftSet U) (F.named_liftSet hU)
    (fun w hw => ⟨(hs hw).1,(F.out_unit w.2).mp (hs hw).2⟩)
  let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Ends)
  have hk := (p.fst.pair ((p.snd.fst.map F.named_inv).pair (p.snd.snd.map F.named_inv))).test hh
  convert hk using 1
  exact Set.ext fun ⟨a,x,y⟩ => F.mono_iff U a x y i

end Frame
end Speissegger.Frechet
