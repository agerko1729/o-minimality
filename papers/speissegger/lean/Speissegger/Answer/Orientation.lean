module

public import Speissegger.QuestionOrientation
public import Speissegger.Answer.Sphere

/-! # Analytic extensions and continuous parametrizations of tangent curves -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {X : Space → Space} {H : Set Space} {I : Set ℝ} {γ : ℝ → Space}

theorem AnalyticField.ambient (h : AnalyticField X) : ambientField X :=
  ⟨h.1,h.intrinsic.extension⟩

theorem ambientField.chart (h : ambientField X) (n : Space) (hn : n ∈ sphere) :
    AnalyticOnNhd ℝ (chartVelocity n X) univ := by
  obtain ⟨_,Y,he,ha⟩ := h
  have hEq : chartVelocity n X = chartVelocity n Y := by
    funext z
    exact congrArg (fderiv ℝ (intoChart n) (fromChart n z)) (he (Sphere.paint_visible hn z).1)
  rw [hEq,chartVelocity_eq hn]
  intro z _
  exact Sphere.analytic_velocity analyticAt_id (Sphere.analytic_reflect analyticAt_const
    ((ha _ (Sphere.paint_visible hn z).1).comp (Sphere.analytic_paint n z)))

theorem ambientField.intrinsic (h : ambientField X) : AnalyticField X := by
  refine ⟨h.1,fun p hp => ?_⟩
  obtain ⟨n,hn,hv⟩ := Sphere.exists_visible hp
  exact ⟨n,hn,hv.2,h.chart n hn _ (mem_univ _)⟩

theorem AnalyticField.neg (h : AnalyticField X) : AnalyticField (-X) := by
  obtain ⟨ht,Y,he,ha⟩ := h.ambient
  apply ambientField.intrinsic
  refine ⟨?_, -Y, fun p hp => congrArg Neg.neg (he hp),fun p hp => (ha p hp).neg⟩
  intro p hp
  change dot p (-X p) = 0
  have hd : dot p (-X p) = -dot p (X p) := by
    unfold dot
    simp only [Prod.fst_neg,Prod.snd_neg,mul_neg,neg_add]
  rw [hd,ht p hp,neg_zero]

theorem AnalyticField.continuousOn (h : AnalyticField X) : ContinuousOn X sphere := by
  obtain ⟨_,Y,he,ha⟩ := h.ambient
  exact ha.continuousOn.congr he

theorem positiveTangent.oriented (h : positiveTangent X H I γ)
    (hX : AnalyticField X) (hs : H ⊆ sphere) : oriented X H I γ := by
  let s := fun t => ‖deriv γ t‖ / ‖X (γ t)‖
  have hc : ContinuousOn γ I := by
    intro t ht
    obtain ⟨_,_,_,_,hd⟩ := h.2 t ht
    exact hd.continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun t => X (γ t)) I :=
    hX.continuousOn.comp hc (fun t ht => hs (h.2 t ht).1)
  refine ⟨s,h.1.norm.div hv.norm (fun t ht => norm_ne_zero_iff.mpr (h.2 t ht).2.1),?_⟩
  intro t ht
  obtain ⟨hH,hn,a,hp,hd⟩ := h.2 t ht
  have he : s t = a := by
    dsimp [s]
    rw [hd.deriv,norm_smul,Real.norm_of_nonneg hp.le,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hn)]
  rw [he]
  exact ⟨hp,hd,hn,hH⟩

theorem oriented.positiveTangent (h : oriented X H I γ)
    (hX : AnalyticField X) (hs : H ⊆ sphere) : positiveTangent X H I γ := by
  obtain ⟨s,hc,hd⟩ := h
  have hv : ContinuousOn (fun t => X (γ t)) I :=
    hX.continuousOn.comp (fun t ht => (hd t ht).2.1.continuousAt.continuousWithinAt)
      (fun t ht => hs (hd t ht).2.2.2)
  refine ⟨(hc.smul hv).congr (fun t ht => (hd t ht).2.1.deriv),?_⟩
  intro t ht
  obtain ⟨hp,hd,hn,hH⟩ := hd t ht
  exact ⟨hH,hn,s t,hp,hd⟩

end Speissegger.Question
