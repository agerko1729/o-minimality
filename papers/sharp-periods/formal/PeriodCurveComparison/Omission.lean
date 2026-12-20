module

public import PeriodCurveComparison.Finite

@[expose] public section

/-!
# Omission of an open disc near each puncture
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

variable {s : Finset ℂ} {f : ℂ → ℂ}

theorem eventually_line (s : Finset ℂ) (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, z ∈ line s :=
  nhdsNE_le_cofinite x s.finite_toSet.compl_mem_cofinite

/-- Otherwise Baire gives a value hit in every punctured neighborhood. -/
theorem omission (ha : AnalyticOnNhd ℂ f (line s)) (hf : ∀ c, (fiber s f c).Finite) (x : ℂ) :
    ∃ c : ℂ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ z in 𝓝[≠] x, a ≤ ‖f z - c‖ := by
  rcases ha.is_constant_or_isOpen (connected s) with ⟨c,hc⟩ | ho
  · refine ⟨c+1,1,one_pos, (eventually_line s x).mono fun z hz => ?_⟩
    simp [hc z hz]
  let V := fun n : ℕ => Metric.ball x (1 / (n + 1 : ℝ)) ∩ {x}ᶜ
  have hb : (𝓝[≠] x).HasBasis (fun _ : ℕ => True) V :=
    nhdsWithin_hasBasis Metric.nhds_basis_ball_inv_nat_succ _
  let U := fun n => f '' (V n ∩ line s)
  have hu : ∀ n, IsOpen (U n) := fun n => ho _ inter_subset_right
    ((Metric.isOpen_ball.inter isOpen_compl_singleton).inter (open_line s))
  have he : ¬∀ n, Dense (U n) := by
    intro h
    obtain ⟨c,hc⟩ := (dense_iInter_of_isOpen hu h).nonempty
    obtain ⟨n,_,hn⟩ := hb.mem_iff.mp (nhdsNE_le_cofinite x (hf c).compl_mem_cofinite)
    obtain ⟨z,⟨hz,ht⟩,eq⟩ := mem_iInter.mp hc n
    exact hn hz ⟨ht,eq⟩
  obtain ⟨n,hn⟩ := not_forall.mp he
  obtain ⟨c,hc⟩ := not_forall.mp hn
  obtain ⟨a,hp,hd⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hc)
  refine ⟨c,a,hp,?_⟩
  filter_upwards [hb.mem_of_mem (i := n) trivial, eventually_line s x] with z hz ht
  exact le_of_not_gt fun e => hd (show f z ∈ Metric.ball c a by simpa [dist_eq_norm] using e)
    (subset_closure ⟨z,⟨hz,ht⟩,rfl⟩)

end SharpPeriods.CurveComparison
