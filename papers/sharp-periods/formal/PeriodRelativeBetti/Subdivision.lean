module

public import PeriodRelativeBetti.IntegralChains

@[expose] public section

/-!
# Subdivision of integral singular cycles and an integral chain homotopy
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory Cycles
open Cycles.Chains (Simp Delta)
open scoped Classical

namespace IntegralChains

variable {α β : Type} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n p : ℕ}

abbrev whole (α : Type) := (scalar (α := α)).range

theorem whole_atom (i : α) : Chains.atom i ∈ whole α := ⟨atom i,atom_eq i⟩

theorem whole_push (g : α → β) {u : Chains.Free α} (hu : u ∈ whole α) : Chains.push g u ∈ whole β := by
  obtain ⟨v,rfl⟩ := hu
  exact ⟨push g v,push_eq _ _⟩

theorem whole_sign {k : ℕ} (i : Fin k) {u : Chains.Free α} (hu : u ∈ whole α) :
    Chains.sign i • u ∈ whole α := by
  simpa only [Chains.sign,← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one] using
    (whole α).smul_mem ((-1:ℤ)^i.val) hu

theorem whole_sides {v : Chains.Chain (Delta n) p} (hv : v ∈ whole _) : Chains.sides n p v ∈ whole _ := by
  rw [Chains.sides_apply]
  exact Submodule.sum_mem _ fun i _ => whole_sign i (whole_push _ hv)

theorem whole_mesh (n : ℕ) : Chains.mesh n ∈ whole _ := by
  induction n with
  | zero => exact whole_atom _
  | succ n ih => exact whole_push _ (whole_sides ih)

theorem whole_connecting (n : ℕ) : Chains.connecting n ∈ whole _ := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    exact whole_push _ (Submodule.sub_mem _ (Submodule.sub_mem _ (whole_atom _) (whole_mesh _)) (whole_sides ih))

theorem whole_transform (f : Chains.Free α →ₗ[ℂ] Chains.Free β)
    (hf : ∀ i, f (Chains.atom i) ∈ whole β) {u : Chains.Free α} (hu : u ∈ whole α) : f u ∈ whole β := by
  obtain ⟨v,rfl⟩ := hu
  rw [← Chains.sum_atoms (scalar v),map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul,value,Int.cast_smul_eq_zsmul ℂ]
    exact (whole β).smul_mem _ (hf i)

theorem whole_action {v : Chains.Chain (Delta n) p} (hv : v ∈ whole _)
    {u : Chains.Chain X n} (hu : u ∈ whole _) : Chains.action v u ∈ whole _ := by
  apply whole_transform _ _ hu
  intro i
  rw [Chains.action_atom]
  exact whole_push _ hv

def subdivide (c : Chain X n) : Chain X n :=
  (whole_action (whole_mesh n) (show scalar c ∈ whole _ from ⟨c,rfl⟩)).choose

theorem refine_eq (c : Chain X n) : scalar (subdivide c) = Chains.refineChain X n (scalar c) :=
  (whole_action (whole_mesh n) (show scalar c ∈ whole _ from ⟨c,rfl⟩)).choose_spec

def bridge (c : Chain X n) : Chain X (n+1) :=
  (whole_action (whole_connecting n) (show scalar c ∈ whole _ from ⟨c,rfl⟩)).choose

theorem bridge_eq (c : Chain X n) : scalar (bridge c) = Chains.bridge X n (scalar c) :=
  (whole_action (whole_connecting n) (show scalar c ∈ whole _ from ⟨c,rfl⟩)).choose_spec

def down (X : Type) [TopologicalSpace X] : ∀ n, Chain X n →ₗ[ℤ] Chain X n.pred
  | 0 => 0
  | n+1 => boundary X n

abbrev closed (X : Type) [TopologicalSpace X] (n : ℕ) := (down X n).ker

theorem boundary_closed (c : Chain X (n+1)) : boundary X n c ∈ closed X n := by
  cases n with
  | zero => rfl
  | succ n => exact squared c

theorem refine_boundary (c : closed X n) : c.val - subdivide c.val ∈ (boundary X n).range := by
  cases n with
  | zero =>
    have he : subdivide c.val = c.val := injective (by rw [refine_eq,Chains.refineChain,Chains.mesh,Chains.action_fundamental])
    rw [he,sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    refine ⟨bridge c.val,injective ?_⟩
    rw [bdry_eq,bridge_eq,Chains.bridge_boundary,map_sub,refine_eq,← bdry_eq,
      show boundary X n c.val = 0 from c.2,map_zero,map_zero,sub_zero]

theorem repeated (c : closed X n) (k : ℕ) :
    ∃ v : closed X n, scalar v.val = Chains.repeated X n k (scalar c.val) ∧
      c.val - v.val ∈ (boundary X n).range := by
  induction k with
  | zero => exact ⟨c,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨v,hv,hc⟩ := ih
    obtain ⟨w,hw⟩ := refine_boundary v
    have hf : subdivide v.val ∈ closed X n := by
      have h := (closed X n).sub_mem v.2 (boundary_closed w)
      rwa [hw,sub_sub_cancel] at h
    refine ⟨⟨_,hf⟩,?_,?_⟩
    · rw [refine_eq,hv,Chains.repeated_succ]
    · simpa using (boundary X n).range.add_mem hc (refine_boundary v)

/-- Integral representatives subordinate to any open cover by two sets. -/
theorem split {U W : Set X} (hu : IsOpen U) (hw : IsOpen W) (h : ∀ x, x ∈ U ∨ x ∈ W) (c : closed X n) :
    ∃ a : Chain U n, ∃ b : Chain W n, c.val - (mapping (Chains.incl U) n a + mapping (Chains.incl W) n b)
      ∈ (boundary X n).range := by
  let R := U ×ˢ U ∪ W ×ˢ W
  have hd : ∀ x, (x,x) ∈ R := fun x => (h x).imp (fun t => ⟨t,t⟩) (fun t => ⟨t,t⟩)
  obtain ⟨k,hk⟩ := (Chains.small_chain ((hu.prod hu).union (hw.prod hw)) hd (scalar c.val)).exists
  obtain ⟨v,hv,he⟩ := repeated c k
  rw [← hv,supports_iff] at hk
  have hy : v.val ∈ supports (Chains.within U n ∪ Chains.within W n) := by
    intro σ hσ
    by_cases hs : ∀ x, σ x ∈ U
    · exact Or.inl hs
    push Not at hs
    obtain ⟨x,hx⟩ := hs
    exact Or.inr fun y => ((hk hσ x y).resolve_left fun t => hx t.1).2
  rw [supports,Finsupp.supported_union] at hy
  change v.val ∈ supports _ ⊔ supports _ at hy
  rw [← mapping_range,← mapping_range,Submodule.mem_sup] at hy
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,hh⟩ := hy
  exact ⟨a,b,hh ▸ he⟩

end IntegralChains

end SharpPeriods.RelativeBetti
