module

public import PeriodRelativeBettiResolve.Classes

@[expose] public section

/-!
# The augmentation commutes with boundaries modulo the marked locus
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set Cycles.Chains

private theorem weight0 (c : Column) : ∑ e : Column.Edge c (.a 1), c.weight (.a 1) e = 0 := by
  by_cases he : c = .a 0
  · subst c
    change ∑ e : Fin 2, sign e.val = 0
    simp [Fin.sum_univ_two,sign]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h := c.order (.a 1) e
  cases c with
  | a j =>
    change 1 = j+1 at h
    exact (he (congrArg Column.a (by omega))).elim
  | b j => exact e.elim0

variable {N : ℕ} (L : Diagram.System (shape N)) {X : TopCat.{0}} (A : Set X)
  (p : ∀ j, C(L.X j,X))

structure Augmented : Prop where
  arrows : ∀ j l e, (p j).comp (L.map j l e) = p l
  marked : ∀ j, slot N j = .b 0 → ∀ x, p j x ∈ A

namespace Augmented

variable {L A p} (h : Augmented L A p) {k : ℕ} {z : L.Total}
  (hz : z ∈ L.grade (k+1))

include h hz in
theorem edge (i j : (shape N).Node) :
    mapping (p i) k (L.edge i j k (z k j)) ∈ supports (within A k) := by
  by_cases hj : (slot N j).level = 1
  · have e : mapping (p i) k (L.edge i j k (z k j)) =
        (∑ v : (shape N).Edge i j, (shape N).weight i j v) • mapping (p j) k (z k j) := by
      rw [L.edge_apply,map_sum,Finset.sum_smul]
      exact Finset.sum_congr rfl fun v _ => by rw [map_smul,← mapping_comp,h.arrows]
    rw [e]
    have ht : slot N j = .a 1 ∨ slot N j = .b 0 := by
      cases hw : slot N j with
      | a n => rw [hw] at hj;exact Or.inl (congrArg Column.a hj)
      | b n => rw [hw] at hj;exact Or.inr (congrArg Column.b (Nat.succ.inj hj))
    rcases ht with ht|ht
    · have he : ∑ v : (shape N).Edge i j, (shape N).weight i j v = 0 := by
        change ∑ v : Column.Edge (slot N i) (slot N j),(slot N i).weight (slot N j) v = 0
        rw [ht,weight0]
      rw [he,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (mapping_within (p j) (h.marked j ht) _)
  have he : k+(shape N).level j ≠ k+1 := fun e => hj (Nat.add_left_cancel e)
  rw [hz k j he,map_zero,map_zero]
  exact Submodule.zero_mem _

include hz in
theorem vert (j : (shape N).Node) : L.vert k (z (k+1)) j = boundary _ k (z (k+1) j) := by
  rw [L.vert_apply]
  by_cases he : (shape N).level j = 0
  · rw [Diagram.Shape.sign,he,pow_zero,one_smul]
  rw [hz (k+1) j (by omega),map_zero,smul_zero]

include h hz in
theorem diff : project L p k (L.diff z) - boundary X k (project L p (k+1) z) ∈ supports (within A k) := by
  change (∑ i, mapping (p i) k (L.diff z k i)) - boundary _ k (∑ i, mapping (p i) (k+1) (z (k+1) i)) ∈ _
  rw [map_sum,← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [L.diff_apply,Pi.add_apply,map_add,vert hz,← boundary_mapping,add_sub_cancel_left,L.horiz_apply,map_sum]
  exact Submodule.sum_mem _ fun j _ => h.edge hz i j

include h in
theorem cycles (u : L.cycles k) : IsCycle A k (project L p k u) := by
  cases k with
  | zero => trivial
  | succ k =>
    have he := h.diff u.2.1
    rw [show L.diff u.1 = 0 from u.2.2,map_zero,zero_sub,Submodule.neg_mem_iff] at he
    exact he

include h in
theorem bounds (u : L.Total) (hu : u ∈ L.boundaries k) : residue A k (project L p k u) = 0 := by
  obtain ⟨v,hv,rfl⟩ := hu
  exact (residue_eq_zero_iff _).mpr ⟨project L p (k+1) v,h.diff hv⟩

end Augmented

end SharpPeriods.Hyperdescent.Pair
