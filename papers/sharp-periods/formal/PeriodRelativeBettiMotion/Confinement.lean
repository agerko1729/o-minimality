module

public import PeriodRelativeBettiMotion.Times

@[expose] public section

/-!
# Uniform control of arbitrarily many updates near collisions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter unitInterval
open scoped Topology Classical

/-- The only permitted motion is within one of the disjoint
neighborhoods of a reference configuration. -/
def Close (S : Config) (r : ℝ) (x y : ℂ) : Prop :=
  x = y ∨ ∃ c ∈ S, dist x c < 2*r ∧ dist y c < 2*r

variable {S : Config} {r : ℝ} {x y z : ℂ}

theorem Close.trans (h : Close S r x y) (g : Close S r y z) (hS : Apart S r) : Close S r x z := by
  rcases h with rfl | ⟨a,ha,hx,hya⟩
  · exact g
  rcases g with rfl | ⟨b,hb,hyb,hz⟩
  · exact Or.inr ⟨a,ha,hx,hya⟩
  have he : a = b := by
    by_contra hn
    linarith [hS a ha b hb hn,dist_triangle_left a b y,dist_nonneg (x := y) (y := a)]
  exact Or.inr ⟨a,ha,hx,he.symm ▸ hz⟩

theorem Close.bound (h : Close S r x y) (hr : 0 < r) : dist x y < 4*r := by
  rcases h with rfl | ⟨c,_,hx,hy⟩
  · simpa using hr
  · linarith [dist_triangle_right x y c]

theorem close_step {T W : Config} {d : ℝ} (hd : 0 ≤ d) (hd' : 20*d < r)
    (hv : ∀ a ∈ T, ∃ c ∈ S, dist a c < r) (x : ℂ) : Close S r x (update T W d x) := by
  by_cases hz : ∀ a ∈ T, 16*d ≤ dist x a
  · exact Or.inl (shift_support T W d x hz).symm
  push Not at hz
  obtain ⟨a,ha,hx⟩ := hz
  obtain ⟨c,hc,he⟩ := hv a ha
  have hh := dist_triangle x a c
  refine Or.inr ⟨c,hc,by linarith,?_⟩
  change dist (shift T W d x) c < _
  linarith [dist_triangle (shift T W d x) x c,shift_bound T W d x hd]

variable {B : Type} [MetricSpace B] (A : B × I → Config) (k : ℕ) (h : Tracks A)

theorem close_all {b : B} (hS : Apart S r) (hd : 20 * radius A k b < r)
    (hv : ∀ t, ∀ a ∈ A (b,t), ∃ c ∈ S, dist a c < r) (t : I) (n : ℕ) (z : ℂ) :
    Close S r z ((finiteMove A k h n).e (b,t) z) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [finite_next]
    exact ih.trans (close_step (radius_nonneg _ _ _) hd (hv _) _) hS

theorem exists_apart (T : Config) {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, 4*r < ε ∧ Apart T r := by
  let V : Set ℝ := {r | 4*r < ε ∧ Packed T T.card r}
  have ht : Tracks (fun _ : ℝ => T) :=
    ⟨fun _ _ hx => .of_forall fun _ y hy => (hx y hy).self_of_nhds,
      fun _ _ hx _ hy => .of_forall fun _ => ⟨_,hx,hy.self_of_nhds⟩⟩
  have ho : IsOpen V := (isOpen_lt (continuous_const.mul continuous_id) continuous_const).inter
    (open_packed ht _ continuous_id)
  have hm : 0 ∈ V := ⟨by simpa using hε,(packed_zero _ _).mpr le_rfl⟩
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hm)
  have hh : d / 2 ∈ V := hs (by simp [Metric.mem_ball,abs_of_pos hd,hd])
  exact ⟨_,half_pos hd,hh.1,packed_apart hh.2 le_rfl⟩

/-- Uniform in the point of the plane, the time parameter and
the number of steps. This controls inverse maps as well. -/
theorem approaches {b : B} (h₀ : radius A k b = 0) (hs : ∀ t, A (b,t) = A (b,0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 b, ∀ t n z, dist z ((finiteMove A k h n).e (c,t) z) < ε := by
  obtain ⟨r,hr,he,hS⟩ := exists_apart (A (b,0)) hε
  have hh : ∀ᶠ c in 𝓝 b, 20 * radius A k c < r :=
    (continuous_const.mul (continuous_radius A k)).continuousAt.eventually
      (gt_mem_nhds (show 20 * radius A k b < r by rwa [h₀,mul_zero]))
  have hv : ∀ᶠ c in 𝓝 b, ∀ t, ∀ a ∈ A (c,t), ∃ y ∈ A (b,0), dist a y < r := by
    refine uniform_at (fun t => h.upper _ _ (fun a ha => ?_))
    rw [hs t] at ha
    exact (show ∀ᶠ z in 𝓝 a, dist z a < r from Metric.ball_mem_nhds a hr).mono fun _ hz => ⟨a,ha,hz⟩
  filter_upwards [hh,hv] with _ hc hd t n z
  exact ((close_all A k h hS hc hd t n z).bound hr).trans he

end SharpPeriods.RelativeBetti.Motion
