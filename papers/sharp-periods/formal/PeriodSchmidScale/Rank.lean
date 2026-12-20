module

public import PeriodSchmidScale.Leading

@[expose] public section

/-!
# Passing to leading subspaces preserves all filtered dimensions
-/

noncomputable section

namespace SharpPeriods.SchmidScale

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
variable (d : Fin r → ℤ) (t : ℝ) (N Q : Mat r)


variable (X : Submodule ℂ (Vec r))
abbrev rank (X : Submodule ℂ (Vec r)) := Module.finrank ℂ X

theorem twice (k : ℤ) : part d (graded d X) k=part d X k := by
  apply le_antisymm
  · rintro _ ⟨v,h,rfl⟩
    exact project d X k h.1
  intro v h
  have a := part_space d X k h
  exact ⟨v,⟨le_iSup (part d X) k h,nested d k a⟩,retraction d k v a⟩

theorem increment (k : ℤ) :
    rank (part d X k)+rank (X ⊓ weight d (k-1))=rank (X ⊓ weight d k) := by
  let U := X ⊓ weight d k
  let f := (head d k).mulVecLin
  have t : U ⊓ f.ker=X ⊓ weight d (k-1) := by
    ext x
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      exact ⟨u,(lower d k x v).mp w⟩
    rintro ⟨u,v⟩
    have a := increasing d (show k-1≤k by omega) v
    exact ⟨⟨u,a⟩,(lower d k x a).mpr v⟩
  have b := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq U,
    Submodule.map_comap_subtype,t] at b
  exact b

theorem ends : (∃ k,weight d k=⊥) ∧ (∃ k,weight d k=⊤) := by
  obtain ⟨a,ha⟩ := (finite_range d).bddBelow
  obtain ⟨b,hb⟩ := (finite_range d).bddAbove
  refine ⟨⟨a-1,bot_unique ?_⟩,⟨b,top_unique ?_⟩⟩
  · intro x h
    exact funext fun i => h i (lt_of_lt_of_le (by omega : a-1<a) (ha (mem_range_self i)))
  exact fun _ _ i k => ((hb (mem_range_self i)).not_gt k).elim

theorem filtered_rank (k : ℤ) :
    rank (graded d X ⊓ weight d k)=rank (X ⊓ weight d k) := by
  obtain ⟨a,ha⟩ := (ends d).1
  induction k using Int.inductionOn' (b := a) with
  | zero => rw [ha,inf_bot_eq,inf_bot_eq]
  | succ k _ ih =>
    have f := increment d X (k+1)
    have g := increment d (graded d X) (k+1)
    rw [twice,add_sub_cancel_right,ih] at g
    rw [add_sub_cancel_right] at f
    exact g.symm.trans f
  | pred k _ ih =>
    have f := increment d X k
    have g := increment d (graded d X) k
    rw [twice,ih] at g
    exact add_left_cancel (g.trans f.symm)

theorem rank_eq : rank (graded d X)=rank X := by
  obtain ⟨b,hb⟩ := (ends d).2
  simpa [hb] using filtered_rank d X b


end SharpPeriods.SchmidScale
