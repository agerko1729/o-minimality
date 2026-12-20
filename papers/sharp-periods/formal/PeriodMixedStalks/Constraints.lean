module

public import PeriodMixedStalks.Extension

@[expose] public section

/-!
# Linear constraints on complex fibers survive clearing denominators
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles HodgeComparison AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} {U V : S.left.Opens}

abbrev Subspaces (M : S.left.Modules) := ∀ x, Submodule ℂ (Fibre M x)
variable (K : Subspaces M)

def allowed (U : S.left.Opens) : Submodule Γ(S.left,U) Γ(M,U) where
  carrier := {s | ∀ x, Schemes.origin x ∈ U → sectionValue s x ∈ K x}
  zero_mem' x hx := by rw [← germ M x hx,map_zero,map_zero];exact Submodule.zero_mem _
  add_mem' {a b} ha hb x hx := by
    rw [← germ M x hx,map_add,map_add,germ,germ]
    exact (K x).add_mem (ha x hx) (hb x hx)
  smul_mem' t a ha x hx := by
    rw [multiple x hx]
    exact (K x).smul_mem _ (ha x hx)

theorem allowed_cut (k : V ≤ U) {a : Γ(M,U)} (h : a ∈ allowed K U) : Stalk.cut M k a ∈ allowed K V :=
  fun x hx => (restrict_value x k hx a).symm ▸ h x (k hx)

variable (f : M ⟶ N) [Smooth S.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  (a : Γ(S.left,U)) (hU : IsAffineOpen U) (v : Γ(N,U))
local notation "D" => S.left.basicOpen a
local notation "j" => S.left.basicOpen_le a

include hU in
theorem clear_lift (h : Stalk.cut N j v ∈ (allowed K D).map (Map.app f D)) :
    ∃ n : ℕ, a^n • v ∈ (allowed K U).map (Map.app f U) := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨n,w,hn,hw⟩ := extension a s hU
  refine ⟨n,w,?_,eq_sections _ _ fun x hx => ?_⟩
  · intro x hx
    rw [hw x hx]
    by_cases h : Schemes.origin x ∈ D
    · exact (K x).smul_mem _ (hs x h)
    rw [not_ne_iff.mp (mt (basic x hx a).mpr h),zero_pow (Nat.ne_of_gt hn),zero_smul]
    exact (K x).zero_mem
  rw [← Map.section_fiber,hw x hx,map_smul,Map.section_fiber,he,multiple x hx,map_pow]
  by_cases h : Schemes.origin x ∈ D
  · rw [restrict_value x _ h]
  rw [not_ne_iff.mp (mt (basic x hx a).mpr h),zero_pow (Nat.ne_of_gt hn),zero_smul,zero_smul]

end SharpPeriods.MixedStalks
