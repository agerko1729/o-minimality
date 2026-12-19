module

public import PeriodCoherent.Projection
public import PeriodCoherent.Pieces
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-!
# Finite homogeneous generators in a Noetherian graded ambient module
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul Submodule

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M]

def combine {j : ℕ} (x : Fin j → M) : Free ι A j →ₗ[Poly ι A] M where
  toFun t := ∑ i, t i • x i
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

namespace Pieces
variable (W : Pieces ι A M)

theorem generated_of_sums {j : ℕ} (x : Fin j → M) (d : Fin j → ℤ)
    (hx : ∀ i, x i ∈ W.piece (d i))
    (gen : ∀ c v, v ∈ W.piece c → ∃ t : Free ι A j, (∀ i, t i ∈ forms ι A (c-d i)) ∧
      ∑ i, t i • x i = v) : W.Generated := by
  refine ⟨j,d,combine x,fun c => le_antisymm ?_ ?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    change (∑ i, t i • x i) ∈ W.piece c
    refine (W.piece c).sum_mem fun i _ => ?_
    simpa only [sub_add_cancel] using W.mul ((mem_twist _ _ _).mp ht i) (hx i)
  · intro v hv
    obtain ⟨t,ht,he⟩ := gen c v hv
    exact ⟨t,(mem_twist _ _ _).mpr ht,he⟩

theorem generated_of_projection [IsNoetherian (Poly ι A) M] (pick : ℤ → M →ₗ[A] M)
    (self : ∀ c x, x ∈ W.piece c → pick c x = x)
    (hom : ∀ c b x, x ∈ W.piece b → ∀ r : Poly ι A, pick c (r • x) = cut (c-b) r • x) :
    W.Generated := by
  let U : Set M := {x | ∃ c, x ∈ W.piece c}
  obtain ⟨s,hs,he⟩ := (fg_span_iff_fg_span_finset_subset U).mp
    (IsNoetherian.noetherian (span (Poly ι A) U))
  obtain ⟨j,y,hy⟩ := s.finite_toSet.fin_embedding
  let x : Fin j → M := y
  have hr : Set.range x = ↑s := hy
  choose d hd using fun i => hs (hr ▸ Set.mem_range_self i)
  refine W.generated_of_sums x d hd fun c v hv => ?_
  have hm : v ∈ span (Poly ι A) (Set.range x) := by
    rw [hr,← he]
    exact subset_span ⟨c,hv⟩
  obtain ⟨r,hu⟩ := (mem_span_range_iff_exists_fun (Poly ι A)).mp hm
  refine ⟨fun i => cut (c-d i) (r i),fun i => cut_mem _ _,?_⟩
  rw [← self c v hv,← hu,map_sum]
  exact sum_congr rfl fun i _ => (hom _ _ _ (hd i) _).symm

end Pieces

end SharpPeriods.Coherent
