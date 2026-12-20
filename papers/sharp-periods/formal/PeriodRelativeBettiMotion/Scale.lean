module

public import PeriodRelativeBettiMotion.Continuity
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Continuous local scales for open conditions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter Metric
open scoped Classical Topology

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B]

theorem uniform_at {P : A → B → Prop} {x : A}
    (h : ∀ y : B, ∀ᶠ z in 𝓝 (x,y), P z.1 z.2) : ∀ᶠ z in 𝓝 x, ∀ y, P z y :=
  (isCompact_univ.eventually_forall_of_forall_eventually (fun y _ => h y)).mono fun _ hz y => hz y (mem_univ _)

theorem open_forall {P : A → B → Prop} (h : IsOpen {z : A × B | P z.1 z.2}) :
    IsOpen {x : A | ∀ y, P x y} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => uniform_at fun y => h.mem_nhds (hx y)

variable {X : Type} [MetricSpace X] (U : Set (X × ℝ))

def bad := (U ∩ {z | z.2 < 1})ᶜ

def scale (x : X) := infDist (x,0) (bad U) / 2

theorem scale_continuous : Continuous (scale U) :=
  ((continuous_infDist_pt (bad U)).comp (continuous_id.prodMk continuous_const)).div_const _

theorem scale_nonneg (x : X) : 0 ≤ scale U x := div_nonneg infDist_nonneg (by norm_num)

theorem scale_pos (h : IsOpen U) (x : X) : 0 < scale U x ↔ (x,0) ∈ U := by
  have hc : IsClosed (bad U) := (h.inter (isOpen_lt continuous_snd continuous_const)).isClosed_compl
  have hn : (bad U).Nonempty := ⟨(x,1),fun v => lt_irrefl (1:ℝ) v.2⟩
  rw [scale,div_pos_iff_of_pos_right (by norm_num),← hc.notMem_iff_infDist_pos hn]
  simp [bad]

theorem scale_mem {x : X} (h : 0 < scale U x) : (x,scale U x) ∈ U := by
  by_contra hn
  have hb : (x,scale U x) ∈ bad U := fun he => hn he.1
  have he := infDist_le_dist_of_mem (x := (x,0)) hb
  rw [dist_prod_same_left,Real.dist_eq,zero_sub,abs_neg,abs_of_pos h] at he
  unfold scale at h he
  linarith

end SharpPeriods.RelativeBetti.Motion
