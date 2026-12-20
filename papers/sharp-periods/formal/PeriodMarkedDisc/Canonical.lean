module

public import PeriodMarkedDisc.Limit

@[expose] public section

/-!
# Branch independence of the limiting graph in a fixed reference stalk
-/

noncomputable section

namespace SharpPeriods.MarkedDisc

open Set Function Filter MarkedLine MarkedMotion
open RelativeBetti.Monodromy (left punctured parameter translate Lifted periodic)
open scoped Topology
set_option autoImplicit false


variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m)
variable {r : ℝ} (g : C(punctured r,S))
variable {f : Data n m} (p : Parts f) (h : p.Valid r) (e : Reads F g f)
variable {f' : Data n m} (a : Parts f')
include h e

theorem agrees (j : a.Valid r) (d : Reads F g f') (v : left r) :
    limiting p v =ᶠ[𝓝 (0:ℂ)] limiting a v := by
  have t : limiting p v =ᶠ[𝓝[≠] (0:ℂ)] limiting a v := by
    filter_upwards [(Metric.ball_mem_nhds _ (Real.exp_pos r) : Metric.ball (0:ℂ) (Real.exp r) ∈ 𝓝 0)
      |> fun hx => nhdsWithin_le_nhds hx,self_mem_nhdsWithin] with z b hn
    have nz : z≠0 := hn
    have lt : ‖z‖<Real.exp r := by simpa [Metric.mem_ball] using b
    let u : left r := ⟨Complex.log z,by
      change (Complex.log z).re<r
      rw [Complex.log_re]
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr nz)).mpr lt⟩
    obtain ⟨δ,hδ⟩ := RelativeBetti.Monodromy.connector (g.comp (parameter r))
      (u:=u) (v:=v) rfl rfl
    have eq := (untwist F g p h e δ hδ).symm.trans (untwist F g a j d δ hδ)
    have hh := MarkedWeights.unique_graph F _ eq
    rwa [show Complex.exp u.val=z from Complex.exp_log nz] at hh
  have t₀ := tendsto_nhds_unique
    ((analytic p v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((analytic a v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' t.symm)
  filter_upwards [eventually_nhdsWithin_iff.mp t] with z hz
  by_cases he : z=0
  · subst z;exact t₀
  exact hz he


end SharpPeriods.MarkedDisc
