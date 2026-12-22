module

public import Speissegger.Frechet.Named

@[expose] public section

/-!
# Measuring distances in a prescribed metric

The reference and the solution live in the ordinary plane. Their
distance can be measured after a continuous map into a pseudometric
space. Only the comparison with real thresholds needs to be definable.
-/

noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Frechet

set_option autoImplicit false

structure Gauge where
  Y : Type
  [metric : PseudoMetricSpace Y]
  φ : Pair → Y
  continuous : Continuous φ
  named : Definable sourceAtoms {z : ℝ × Pair × Pair | z.1 ≤ dist (φ z.2.1) (φ z.2.2)}

attribute [instance] Gauge.metric

namespace Gauge

def standard : Gauge := ⟨Pair,id,continuous_id,far_plane⟩

variable (M : Gauge)

def Compatible : Prop :=
  ∀ z, ∀ δ > (0:ℝ), ∃ ε > (0:ℝ), ∀ w, dist (M.φ w) (M.φ z) < ε → dist w z < δ

theorem standard_compatible : standard.Compatible := fun _ δ hδ => ⟨δ,hδ,fun _ h => h⟩

theorem compatible_of_inducing (h : IsInducing M.φ) : M.Compatible := by
  intro z δ hδ
  have hn := Metric.ball_mem_nhds z hδ
  rw [h.nhds_eq_comap] at hn
  obtain ⟨U,hU,hsub⟩ := Filter.mem_comap.mp hn
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨ε,hε,fun w hw => hsub (he hw)⟩

theorem uniform (h : M.Compatible) {K : Set Pair} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0:ℝ), ∀ z ∈ K, ∀ w, dist (M.φ w) (M.φ z) < ε → dist w z < δ := by
  have hn : ∀ᶠ e : ℝ in 𝓝 0, ∀ z ∈ K, ∀ w, dist (M.φ w) (M.φ z) < e → dist w z < δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    obtain ⟨e,he,hsmall⟩ := h z _ (half_pos hδ)
    have h₀ : ∀ᶠ p : ℝ × Pair in 𝓝 (0,z), p.1 < e/2 :=
      continuous_fst.continuousAt (Iio_mem_nhds (half_pos he))
    have h₁ : ∀ᶠ p : ℝ × Pair in 𝓝 (0,z), dist p.2 z < δ/2 :=
      (continuous_snd.tendsto ((0:ℝ),z)).eventually (Metric.ball_mem_nhds z (half_pos hδ))
    have h₂ : ∀ᶠ p : ℝ × Pair in 𝓝 (0,z), dist (M.φ p.2) (M.φ z) < e/2 :=
      ((M.continuous.comp continuous_snd).tendsto ((0:ℝ),z)).eventually
        (Metric.ball_mem_nhds (M.φ z) (half_pos he))
    filter_upwards [h₀,h₁,h₂] with p h₀ h₁ h₂
    intro w hw
    have hs := hsmall w (by linarith [dist_triangle (M.φ w) (M.φ p.2) (M.φ z)])
    linarith [dist_triangle w z p.2,dist_comm z p.2]
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hn
  have ht : r/2 ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact ⟨r/2,half_pos hr,hh ht⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem measure {D : Set A} (hD : Definable sourceAtoms D) {p q : A × ℝ → Pair}
    (hp : DefMap sourceAtoms (D ×ˢ I) p) (hq : DefMap sourceAtoms (D ×ˢ I) q)
    (pc : ∀ a ∈ D, ContinuousOn (fun t => p (a,t)) I)
    (qc : ∀ a ∈ D, ContinuousOn (fun t => q (a,t)) I) :
    DefMap sourceAtoms D (fun a => distance (fun t => M.φ (p (a,t))) (fun t => M.φ (q (a,t)))) := by
  let z := DefMap.var (T := sourceAtoms) (X := (A × ℝ) × Pair)
  let R := {z : (A × ℝ) × Pair | z.1.1 ∈ D ∧ z.2 ∈ square}
  have hR : Definable sourceAtoms R := (z.fst.fst.test hD).inter (def_square z.snd)
  let r := z.restrict hR (subset_univ _)
  have h₀ := hp.comp (r.fst.fst.pair r.snd.fst) (fun _ hx => ⟨hx.1,hx.2.1⟩)
  have h₁ := hq.comp (r.fst.fst.pair r.snd.snd) (fun _ hx => ⟨hx.1,hx.2.2⟩)
  have hm := (r.fst.snd.pair (h₁.pair h₀)).preimage M.named
  refine distance_definable source_tests hD (fun a ha => M.continuous.comp_continuousOn (pc a ha))
    (fun a ha => M.continuous.comp_continuousOn (qc a ha)) hm ?_
  intro a ha ε
  ext w
  change ((a ∈ D ∧ w ∈ square) ∧ _) ↔ (w ∈ square ∧ _)
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨ha,h.1⟩,h.2⟩⟩

end Gauge
end Speissegger.Frechet
