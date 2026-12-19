module

public import PeriodCech.Cover

@[expose] public section

/-!
# Subdivision subordinate to any open cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Filter
open scoped Topology

namespace Cover

variable {X : Type} [TopologicalSpace X] {m n : ℕ} (U : Cover X m)

/-- A Lebesgue number is needed only on the compact domain
of each simplex. No metric on the target space is required. -/
theorem radius (σ : Simp X n) : ∃ r > 0, ∀ x, ∃ i, ∀ y,
    dist (coordinates n y) (coordinates n x) < r → σ y ∈ U.opens i := by
  have hh (i : Fin m) : ∃ B : Set (Fin (n+1) → ℝ), IsOpen B ∧
      (coordinates n) ⁻¹' B = σ ⁻¹' U.opens i :=
    (coordinates_emb n).isInducing.isOpen_iff.mp ((U.isOpen i).preimage σ.continuous)
  choose B hB he using hh
  have cover : range (coordinates n) ⊆ ⋃ i, B i := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := U.covers (σ x)
    refine mem_iUnion_of_mem i ?_
    exact (Set.ext_iff.mp (he i) x).mpr hi
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric (isCompact_range (coordinates n).continuous) hB cover
  refine ⟨r,hr,fun x => ?_⟩
  obtain ⟨i,hi⟩ := h _ (mem_range_self x)
  exact ⟨i,fun y hy => (Set.ext_iff.mp (he i) y).mp (hi hy)⟩

theorem small_atom (σ : Simp X n) :
    ∀ᶠ k in atTop, repeated X n k (atom σ) ∈ supports (U.small n) := by
  obtain ⟨r,hr,h⟩ := U.radius σ
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n) (ratio_lt_one n)
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
  have he : atom σ = mapping σ n (fundamental n) := by simp [fundamental]
  rw [he,repeated_natural]
  refine supports_push ?_ (repeated_narrow n k)
  intro τ hτ
  obtain ⟨i,hi⟩ := h (τ (.single 0))
  exact ⟨i,fun y => hi _ ((width_dist hτ.2 y (.single 0)).trans_lt hk)⟩

theorem small_chain (c : Chain X n) :
    ∀ᶠ k in atTop, repeated X n k c ∈ supports (U.small n) := by
  have h := (eventually_all_finset c.support).mpr (fun σ _ => U.small_atom σ)
  exact h.mono fun _ hk => apply_supported _ (S := ↑c.support) hk (fun _ hi => hi)

theorem small_cycle {A : Set X} (v : H A n) :
    ∃ c ∈ supports (U.small n), Represents A n c v := by
  obtain ⟨c,hc⟩ := representative A n v
  obtain ⟨k,hk⟩ := (U.small_chain c).exists
  exact ⟨_,hk,repeated_represents hc k⟩

theorem action_small {p : ℕ} (v : Chain (Delta n) p) {c : Chain X n} (h : c ∈ supports (U.small n)) :
    action v c ∈ supports (U.small p) := by
  refine apply_supported _ ?_ h
  rintro σ ⟨a,ha⟩
  have hu := action_within v (supported_atom ha)
  exact fun _ hτ => ⟨a,hu hτ⟩

theorem repeated_small {c : Chain X n} (hc : c ∈ supports (U.small n)) (k : ℕ) :
    repeated X n k c ∈ supports (U.small n) := by
  induction k with
  | zero => simpa only [repeated_zero] using hc
  | succ k ih => rw [repeated_succ]; exact U.action_small (mesh n) ih

end Cover
end SharpPeriods.Cech
