module

public import PeriodRelativeBettiDescent.Support

@[expose] public section

/-!
# Relative integral chains and the subdivision homotopy
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set Cycles IntegralChains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}

theorem refine_in {c : Chain X n} (h : c ∈ L U n) : subdivide c ∈ L U n := by
  rw [supported,← supports_iff] at h ⊢
  rw [refine_eq]
  exact Chains.action_within _ h

theorem bridge_in {c : Chain X n} (h : c ∈ L U n) : bridge c ∈ L U (n+1) := by
  rw [supported,← supports_iff] at h ⊢
  rw [bridge_eq]
  exact Chains.action_within _ h

theorem down_refine {c : Chain X n} (h : down X n c ∈ L V n.pred) : down X n (subdivide c) ∈ L V n.pred := by
  cases n with
  | zero => exact (L V _).zero_mem
  | succ n =>
    change boundary X n _ ∈ _
    have he : boundary X n (subdivide c) = subdivide (boundary X n c) :=
      injective (by rw [bdry_eq,refine_eq,Chains.boundary_refine,refine_eq,bdry_eq])
    rw [he]
    exact refine_in h

def Reduces (U V : Set X) (c d : Chain X n) :=
  ∃ e ∈ L U (n+1), c - d - boundary X n e ∈ L V n

theorem Reduces.trans {a b c : Chain X n} (h : Reduces U V a b) (h' : Reduces U V b c) : Reduces U V a c := by
  obtain ⟨d,hd,h₁⟩ := h
  obtain ⟨e,he,h₂⟩ := h'
  refine ⟨d+e,(L U _).add_mem hd he,?_⟩
  rw [map_add,show a - c - (boundary X n d + boundary X n e) =
    (a - b - boundary X n d) + (b - c - boundary X n e) by abel]
  exact (L V n).add_mem h₁ h₂

theorem reduces {c : Chain X n} (h : c ∈ L U n) (hg : down X n c ∈ L V n.pred) :
    Reduces U V c (subdivide c) := by
  cases n with
  | zero =>
    have he : subdivide c = c := injective (by rw [refine_eq,Chains.refineChain,Chains.mesh,Chains.action_fundamental])
    exact ⟨0,(L U _).zero_mem,by simp [he]⟩
  | succ n =>
    have he : boundary X (n+1) (bridge c) = c - subdivide c - bridge (boundary X n c) :=
      injective (by rw [bdry_eq,bridge_eq,Chains.bridge_boundary,map_sub,map_sub,refine_eq,bridge_eq,bdry_eq])
    refine ⟨bridge c,bridge_in h,?_⟩
    rw [he,sub_sub_cancel]
    exact bridge_in hg

theorem iteration {c : Chain X n} (hc : c ∈ L U n) (hg : down X n c ∈ L V n.pred) (k : ℕ) :
    ∃ d ∈ L U n, down X n d ∈ L V n.pred ∧ IntegralChains.scalar d = Chains.repeated X n k (IntegralChains.scalar c) ∧ Reduces U V c d := by
  induction k with
  | zero => exact ⟨c,hc,hg,by simp,0,(L U _).zero_mem,by simp⟩
  | succ k ih =>
    obtain ⟨d,hd,he,hf,hh⟩ := ih
    exact ⟨subdivide d,refine_in hd,down_refine he,by rw [refine_eq,hf,Chains.repeated_succ],
      hh.trans (reduces hd he)⟩

end SharpPeriods.RelativeBetti.Descent
