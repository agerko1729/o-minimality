module

public import PeriodRelativeBettiImage.Small
public import PeriodRelativeBettiImage.Coordinates

@[expose] public section

/-!
# Exactness of the cochains vanishing on all small simplices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set Cycles Cycles.Chains Filter
open scoped Topology

namespace Covering

variable {I X : Type} [TopologicalSpace X] {Z : Set X} (B : Covering I Z) {n : ℕ}

/-- Two subdivisions differ by a boundary and a further chain
supported over the boundary of the original chain. -/
theorem unchanged (a : Chain X (n+1) →ₗ[ℂ] ℂ)
    (ha : supports (B.small (n+1)) ≤ a.ker)
    (hd : ∀ c, a (boundary X (n+1) c) = 0)
    {c : Chain X (n+1)} (hc : boundary X n c ∈ supports (B.small n)) (k : ℕ) :
    a (repeated X (n+1) k c) = a c := by
  induction k with
  | zero => rw [repeated_zero]
  | succ k ih =>
    let z := repeated X (n+1) k c
    have hz : boundary X n z ∈ supports (B.small n) := by
      rw [show boundary X n z = repeated X n k (boundary X n c) from boundary_repeated _ _]
      exact B.repeated_small hc k
    have he : a (bridge X n (boundary X n z)) = 0 := ha (B.action_small _ hz)
    have hh := hd (bridge X (n+1) z)
    rw [bridge_boundary,map_sub,map_sub,he,sub_zero,sub_eq_zero] at hh
    rw [repeated_succ]
    exact hh.symm.trans ih

/-- Factor the cocycle through the boundary modulo small chains.
The resulting primitive is itself zero on small chains. -/
theorem primitive (a : Chain X (n+1) →ₗ[ℂ] ℂ)
    (ha : supports (B.small (n+1)) ≤ a.ker)
    (hd : ∀ c, a (boundary X (n+1) c) = 0) :
    ∃ b : Chain X n →ₗ[ℂ] ℂ, supports (B.small n) ≤ b.ker ∧ b.comp (boundary X n) = a := by
  let M := supports (B.small n)
  let f := M.mkQ.comp (boundary X n)
  have h : f.ker ≤ a.ker := by
    intro c hc
    have e : boundary X n c ∈ M := M.ker_mkQ ▸ (show boundary X n c ∈ M.mkQ.ker from hc)
    obtain ⟨k,hk⟩ := (B.small_chain c).exists
    exact (B.unchanged a ha hd e k).symm.trans (ha hk)
  obtain ⟨g,hg⟩ := factor f a h
  refine ⟨g.comp M.mkQ,fun c hc => ?_,hg⟩
  have e : M.mkQ c = 0 := by change c ∈ M.mkQ.ker; rwa [M.ker_mkQ]
  change g (M.mkQ c) = 0
  rw [e,map_zero]

end Covering

end SharpPeriods.RelativeBetti.Image
