module

public import PeriodMonodromyDegree.Lefschetz

@[expose] public section

/-!
# Equality of weight degrees forces compatibility and Lefschetz on the subspace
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


def Balanced (W M : Flag ℂ V) (A : Submodule ℂ V) :=
  ∀ (i : ℤ) (r : ℕ),delta (mixedRank W M A (i+r)) i=delta (mixedRank W M A (i-r)) i

omit [FiniteDimensional ℂ V] in
theorem same (k : ℤ) (a : M k=M (k-1)) (i : ℤ) :
    joint W M A k i=X k i ∧ μ k i=0 := by
  have v : A⊓M (k-1)≤M (k-1)⊔W i := inf_le_right.trans le_sup_left
  rw [mixedRank,layer,joint,a,inf_eq_left.mpr v,sup_eq_left.mpr inf_le_left,sub_self]
  exact ⟨rfl,rfl⟩

include h in
omit [FiniteDimensional ℂ V] in
theorem total {s : Finset ℤ} (g : ∀ k,k∉s → M k=M (k-1)) :
    ∑ k∈s,degree (jointRank W M A k)=weight W A := by
  rw [←(FiltrationDegree.sum s _ _ (joint_ends W M A h.weights)).2]
  unfold weight
  congr 1
  ext i
  exact FiltrationDegree.dimension_sum g h.relative _

include h q in
theorem comparison : weight M A≤weight W A ∧
    (weight W A≤weight M A → Compatible W M A ∧ Balanced W M A) := by
  obtain ⟨s,u⟩ := FiltrationDegree.range_of h.relative
  have v := FiltrationDegree.columns (mixed_ends W M A h.weights h.relative)
    (fun k p i => (same k (u k p) i).2) (fun i r => (lefschetz h q i r).1)
  rw [FiltrationDegree.weight_sum u] at v
  have j (k : ℤ) := decrease W M A h.weights h.relative k
  have m := Finset.sum_le_sum (s:=s) (fun k _ => (j k).1)
  rw [total h u] at m
  refine ⟨v.1.trans m,fun x => ⟨fun k => ?_,v.2 (m.trans x)⟩⟩
  by_cases p : k∈s
  · apply (j k).2
    rw [←total h u] at x
    exact (FiltrationDegree.sum_strict s _ _ (fun k _ => (j k).1) (x.trans v.1) k p).ge
  exact fun i => (same k (u k p) i).1


end SharpPeriods.MonodromyDegree
