module

public import PeriodMonodromyDegree.Interval

@[expose] public section

/-!
# Lefschetz injection on every monodromy-stable subspace
-/

noncomputable section

namespace SharpPeriods.MonodromyDegree

open Set Function Module
open KashiwaraGlue (Flag Bounded)
open KashiwaraNumbers (dim jump dimension)
open scoped BigOperators Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {M W : Flag ℂ V} {A B C D : Submodule ℂ V}
open FiltrationDegree (rank weight delta degree Ends mono equality)
open KashiwaraGlue (Relative stable_power move_power represent by_sub)
variable (W M : Flag ℂ V) (A : Submodule ℂ V)
variable {W M A} {N : End ℂ V} (h : Relative N W M) (q : MapsTo N A A)
local notation "X" => layer W M A
local notation "μ" => mixedRank W M A


include h q
omit [FiniteDimensional ℂ V] in
theorem shift (i k : ℤ) (r : ℕ) : MapsTo (N^r) (X k i) (X (k-2*r) i) := by
  rintro x ⟨⟨p,v⟩,u⟩
  obtain ⟨a,e,b,s,t⟩ := Submodule.mem_sup.mp u
  refine ⟨⟨stable_power q r p,move_power h.move r v⟩,?_⟩
  rw [←t,map_add,show k-2*(r:ℤ)-1=k-1-2*r by omega]
  exact Submodule.add_mem_sup (move_power h.move r e) (stable_power (h.stable _) r s)

omit q [FiniteDimensional ℂ V] in
theorem injects (i : ℤ) (r : ℕ) (v : V) (x : v∈X (i+r) i)
    (y : (N^r) v∈X (i-r) (i-1)) : v∈X (i+r) (i-1) := by
  obtain ⟨u,z,t⟩ := represent (h.relative.mono (by omega)) x.1.2 x.2
  have p := move_power h.move r t
  rw [map_sub,show i+(r:ℤ)-1-2*r=i-r-1 by omega] at p
  let L := M (i-r-1)⊔W (i-1)
  have j : (N^r) u∈L := by
    rw [←sub_sub_cancel ((N^r) v) ((N^r) u)]
    exact L.sub_mem y.2 (Submodule.mem_sup_left p)
  have b := h.injective i r u ⟨z.2,z.1⟩ (by rw [sup_comm];exact j)
  rw [sup_comm] at b
  refine ⟨x.1,?_⟩
  rw [←sub_add_cancel v u]
  exact (M (i+r-1)⊔W (i-1)).add_mem (Submodule.mem_sup_left t) b

omit h q [FiniteDimensional ℂ V] in
theorem diff (k i : ℤ) : delta (μ k) i=dim (X k i)-dim (X k (i-1)) := by
  unfold delta mixedRank
  omega

theorem lefschetz (i : ℤ) (r : ℕ) :
    delta (μ (i+r)) i≤delta (μ (i-r)) i ∧
    (delta (μ (i-r)) i≤delta (μ (i+r)) i → ∀ y∈X (i-r) i,
      ∃ x∈X (i+r) i,(N^r) x-y∈X (i-r) (i-1)) := by
  have v (k : ℤ) : X k (i-1)≤X k i := inf_le_inf_left _ (sup_le_sup_left (h.weights.mono (by omega)) _)
  have m (k : ℤ) : MapsTo (N^r) (X (i+r) k) (X (i-r) k) := by
    rw [show i-(r:ℤ)=i+r-2*r by omega]
    exact shift h q _ _ _
  rw [diff,diff]
  exact interval (N^r) (v _) (v _) (m i) (m (i-1)) (injects h i r)


end SharpPeriods.MonodromyDegree
