module

public import PeriodCurveComparison.Disk

@[expose] public section

/-!
# Uniqueness of a horizontal germ from its value
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

variable {s : Finset ℂ} {r : ℕ}
variable {U : Set ℂ} {A : ℂ → Mat r} {z : ℂ} {y : ℂ → Vector r}

open Matrix

def Column (A : ℂ → Mat r) (U : Set ℂ) (y : ℂ → Vector r) : Prop :=
  ∀ z ∈ U, HasDerivAt y (A z *ᵥ y z) z

theorem Column.analytic (h : Column A U y) (hu : IsOpen U) : AnalyticOnNhd ℂ y U :=
  DifferentiableOn.analyticOnNhd (fun z hz => (h z hz).differentiableAt.differentiableWithinAt) hu

namespace Frame
variable (F : Frame A U)

theorem left (hz : z ∈ U) (v : Vector r) : F.back z *ᵥ F.forward z *ᵥ v = v := by
  rw [mulVec_mulVec,F.inv z hz,one_mulVec]

theorem right (hz : z ∈ U) (v : Vector r) : F.forward z *ᵥ F.back z *ᵥ v = v := by
  rw [mulVec_mulVec,mul_eq_one_comm.mp (F.inv z hz),one_mulVec]

def basis (z : ℂ) (hz : z ∈ U) : Vector r ≃ Vector r :=
  ⟨(F.forward z).mulVec,(F.back z).mulVec,F.left hz,F.right hz⟩

theorem solves (v : Vector r) : Column A U (fun z => F.forward z *ᵥ v) := by
  intro t ht
  have h := (F.rule t ht).act (hasDerivAt_const t v)
  simpa only [mulVec_mulVec,mulVec_zero,add_zero] using h

theorem reverse (hz : z ∈ U) {v : Vector r} (h : HasDerivAt y (A z *ᵥ y z + v) z) :
    HasDerivAt (fun t => F.back t *ᵥ y t) (F.back z *ᵥ v) z := by
  have he := (F.rule_back z hz).act h
  simpa only [neg_mulVec,mulVec_add,mulVec_mulVec,neg_add_cancel_left] using he

theorem local_constant (hu : U ∈ 𝓝 z) {V : Set ℂ} (hv : V ∈ 𝓝 z) (h : Column A V y) :
    ∀ᶠ t in 𝓝 z, F.back t *ᵥ y t = F.back z *ᵥ y z := by
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hv)
  have he (t) (ht : t ∈ Metric.ball z d) : HasDerivAt (fun u => F.back u *ᵥ y u) 0 t := by
    have e := F.reverse (hs ht).1 (v := 0) (by rw [add_zero]; exact h t (hs ht).2)
    rwa [mulVec_zero] at e
  filter_upwards [Metric.ball_mem_nhds _ hd] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun t ht => (he t ht).differentiableAt.differentiableWithinAt) (fun t ht => (he t ht).deriv)
    ht (Metric.mem_ball_self hd)

include F in
theorem unique (hu : U ∈ 𝓝 z) {V W : Set ℂ} (hv : V ∈ 𝓝 z) (hw : W ∈ 𝓝 z)
    {x y : ℂ → Vector r} (hx : Column A V x) (hy : Column A W y) (h : x z = y z) :
    x =ᶠ[𝓝 z] y := by
  filter_upwards [hu,F.local_constant hu hv hx,F.local_constant hu hw hy] with t ht he hg
  rw [← F.right ht (x t),he,h,← hg,F.right ht]

end Frame

end SharpPeriods.CurveComparison
