module

public import PeriodFiltrationDegree.Spaces

@[expose] public section

/-!
# The two induced weight filtrations on a monodromy grade of a subspace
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


def layer (k i : ℤ) := (A⊓M k)⊓(M (k-1)⊔W i)
def joint (k i : ℤ) := (A⊓M (k-1))⊔((A⊓M k)⊓W i)
def mixedRank (k i : ℤ) := dim (layer W M A k i)-dim (A⊓M (k-1))
def jointRank (k i : ℤ) := delta (rank M (A⊓W i)) k
def Compatible := ∀ k i,joint W M A k i=layer W M A k i

variable (w : Bounded W) (m : Bounded M) (k i : ℤ)
include m
omit [FiniteDimensional ℂ V] in
theorem inside : joint W M A k i≤layer W M A k i :=
  sup_le (le_inf (inf_le_inf_left _ (m.mono (by omega))) (inf_le_right.trans le_sup_left))
    (le_inf inf_le_left (inf_le_right.trans le_sup_right))

theorem joint_dim : dim (joint W M A k i)=dim (A⊓M (k-1))+jointRank W M A k i := by
  rw [joint,KashiwaraNumbers.grade_dim _ _ _ (inf_le_inf_left A (m.mono (by omega)))]
  simp only [jump,jointRank,delta,rank,inf_assoc,inf_left_comm]

theorem compare : jointRank W M A k i≤mixedRank W M A k i ∧
    (mixedRank W M A k i≤jointRank W M A k i → joint W M A k i=layer W M A k i) := by
  have v := inside W M A m k i
  have t := mono v
  have x := joint_dim W M A m k i
  unfold mixedRank
  exact ⟨by omega,fun p => equality v (by omega)⟩

include w
omit [FiniteDimensional ℂ V] in
theorem mixed_ends : Ends (mixedRank W M A k) (delta (rank M A) k) := by
  obtain ⟨u,hu⟩ := w.first
  obtain ⟨v,hv⟩ := w.last
  refine ⟨⟨u,fun i' b => ?_⟩,v,fun i' b => ?_⟩
  · rw [mixedRank,layer,bot_unique ((w.mono b).trans hu.le),sup_bot_eq,inf_assoc,
      inf_eq_right.mpr (m.mono (by omega)),sub_self]
  rw [mixedRank,layer,top_unique (hv.ge.trans (w.mono b)),sup_top_eq,inf_top_eq]
  rfl

omit m [FiniteDimensional ℂ V] in
theorem joint_ends : Ends (jointRank W M A k) (delta (rank M A) k) := by
  convert (FiltrationDegree.bounded w (A⊓M k)).sub (FiltrationDegree.bounded w (A⊓M (k-1))) using 1
  · ext i';simp only [jointRank,delta,rank,inf_right_comm]
  rfl

theorem decrease : degree (mixedRank W M A k)≤degree (jointRank W M A k) ∧
    (degree (jointRank W M A k)≤degree (mixedRank W M A k) → ∀ i',joint W M A k i'=layer W M A k i') := by
  have q := FiltrationDegree.compare (joint_ends W M A w k) (mixed_ends W M A w m k)
    (fun i' => (compare W M A m k i').1)
  exact ⟨q.1,fun t i' => (compare W M A m k i').2 (congrFun (q.2 t) i').ge⟩


end SharpPeriods.MonodromyDegree
