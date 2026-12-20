module

public import PeriodCycles.Small
public import PeriodCycles.Correction

@[expose] public section

/-!
# Small chains for arbitrary covers, relative to a subspace
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set Cycles Cycles.Chains Filter
open scoped Topology

variable {I X : Type} [TopologicalSpace X] {n : ℕ}

structure Covering (I : Type) (Z : Set X) where
  opens : I → Set X
  isOpen : ∀ i, IsOpen (opens i)
  covers : ∀ x, ∃ i, x ∈ opens i

namespace Covering

variable {Z : Set X} (B : Covering I Z)

/-- The entire relative subcomplex is included even when no single
member of the cover contains it. -/
def small (j : ℕ) : Set (Simp X j) :=
  {σ | (∃ i, σ ∈ within (B.opens i) j) ∨ σ ∈ within Z j}

/-- A Lebesgue number is needed only on the compact domain
of each simplex. No metric on the target space is required. -/
theorem radius (σ : Simp X n) : ∃ r > 0, ∀ x, ∃ i, ∀ y,
    dist (coordinates n y) (coordinates n x) < r → σ y ∈ B.opens i := by
  have hh (i : I) : ∃ T : Set (Fin (n+1) → ℝ), IsOpen T ∧
      (coordinates n) ⁻¹' T = σ ⁻¹' B.opens i :=
    (coordinates_emb n).isInducing.isOpen_iff.mp ((B.isOpen i).preimage σ.continuous)
  choose T hB he using hh
  have cover : range (coordinates n) ⊆ ⋃ i, T i := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := B.covers (σ x)
    refine mem_iUnion_of_mem i ?_
    exact (Set.ext_iff.mp (he i) x).mpr hi
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric (isCompact_range (coordinates n).continuous) hB cover
  refine ⟨r,hr,fun x => ?_⟩
  obtain ⟨i,hi⟩ := h _ (mem_range_self x)
  exact ⟨i,fun y hy => (Set.ext_iff.mp (he i) y).mp (hi hy)⟩

theorem small_atom (σ : Simp X n) :
    ∀ᶠ k in atTop, repeated X n k (atom σ) ∈ supports (B.small n) := by
  obtain ⟨r,hr,h⟩ := B.radius σ
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n) (ratio_lt_one n)
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
  have he : atom σ = mapping σ n (fundamental n) := by simp [fundamental]
  rw [he,repeated_natural]
  refine supports_push ?_ (repeated_narrow n k)
  intro τ hτ
  obtain ⟨i,hi⟩ := h (τ (.single 0))
  exact Or.inl ⟨i,fun y => hi _ ((width_dist hτ.2 y (.single 0)).trans_lt hk)⟩

theorem small_chain (c : Chain X n) :
    ∀ᶠ k in atTop, repeated X n k c ∈ supports (B.small n) := by
  have h := (eventually_all_finset c.support).mpr (fun σ _ => B.small_atom σ)
  exact h.mono fun _ hk => apply_supported _ (S := ↑c.support) hk (fun _ hi => hi)

theorem action_small {p : ℕ} (v : Chain (Delta n) p) {c : Chain X n} (h : c ∈ supports (B.small n)) :
    action v c ∈ supports (B.small p) := by
  refine apply_supported _ ?_ h
  rintro σ (⟨a,ha⟩|ha)
  · have hu := action_within v (supported_atom ha)
    exact fun _ hτ => Or.inl ⟨a,hu hτ⟩
  · have hu := action_within v (supported_atom ha)
    exact fun _ hτ => Or.inr (hu hτ)

theorem repeated_small {c : Chain X n} (hc : c ∈ supports (B.small n)) (k : ℕ) :
    repeated X n k c ∈ supports (B.small n) := by
  induction k with
  | zero => simpa only [repeated_zero] using hc
  | succ k ih => rw [repeated_succ]; exact B.action_small (mesh n) ih

end Covering

end SharpPeriods.RelativeBetti.Image
