module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Bounded

@[expose] public section

/-!
# Mayer–Vietoris induction with a degree for each nonempty intersection
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open Set

variable {X ι : Type} (s : Finset ι) (F : ι → Set X) (v : Set X)

theorem union_inter : s.sup (fun i => v ∩ F i) = v ∩ s.sup F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sup_insert,ih]
    exact (inter_union_distrib_left v _ _).symm

theorem intersection_inter (hs : s.Nonempty) : s.inf (fun i => v ∩ F i) = v ∩ s.inf F := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := hs
    refine le_inf ((Finset.inf_le hi).trans inf_le_left) (Finset.le_inf ?_)
    exact fun a ha => (Finset.inf_le ha).trans inf_le_right
  · exact Finset.le_inf fun i hi => inf_le_inf le_rfl (Finset.inf_le hi)

variable (P : Set X → ℕ → Prop)

/-- Only intersections of positive multiplicity are requested. -/
def Faces (k : ℕ) := ∀ t ⊆ s, t.Nonempty → P (t.inf F) (k+1-t.card)

/-- The hypotheses of the binary connecting argument, with predecessor
degree read as zero in degree zero. -/
def Binary := ∀ v w k, P v k → P w k → P (v ∩ w) (k-1) → P (v ∪ w) k

theorem unions (h : Binary P) (k : ℕ) (hs : s.Nonempty) (hf : Faces s F P k) :
    P (s.sup F) k := by
  classical
  induction s using Finset.induction_on generalizing F k with
  | empty => simp at hs
  | insert i s hi ih =>
    have a : P (F i) k := by
      have hh := hf {i} (by simp) (Finset.singleton_nonempty _)
      simpa using hh
    by_cases e : s.Nonempty
    · rw [Finset.sup_insert]
      have b : P (s.sup F) k :=
        ih F k e (fun t ht => hf t (ht.trans (Finset.subset_insert ..)))
      refine h (F i) (s.sup F) k a b ?_
      rw [← union_inter]
      apply ih (fun j => F i ∩ F j) (k-1) e
      intro t ht hn
      have f := hf (insert i t) (Finset.insert_subset_insert i ht) (Finset.insert_nonempty _ _)
      have hm : i ∉ t := fun h => hi (ht h)
      have hpos := Finset.card_pos.mpr hn
      have he : k+1-(insert i t).card = (k-1)+1-t.card := by rw [Finset.card_insert_of_notMem hm];omega
      rw [he,Finset.inf_insert] at f
      rw [intersection_inter t F (F i) hn]
      exact f
    · rw [Finset.not_nonempty_iff_eq_empty.mp e]
      simpa using a

end SharpPeriods.Reducible
