module

public import PeriodReducible.Unions

@[expose] public section

/-!
# Intersections of at most `k+1` members suffice in degree `k`
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open Set

variable {X ι : Type} (s : Finset ι) (F : ι → Set X) (P : Set X → ℕ → Prop)

/-- Intersections larger than the cohomological degree plus one
cannot contribute, since the degree zero restriction map is injective. -/
def Relevant (k : ℕ) := ∀ t ⊆ s, t.Nonempty → t.card ≤ k+1 → P (t.inf F) (k+1-t.card)

theorem truncated (h : Binary P) (e : ∀ v w, P v 0 → P w 0 → P (v ∪ w) 0)
    (k : ℕ) (hs : s.Nonempty) (hf : Relevant s F P k) : P (s.sup F) k := by
  classical
  induction s using Finset.induction_on generalizing F k with
  | empty => simp at hs
  | insert i s hi ih =>
    have a : P (F i) k := by
      have hh := hf {i} (by simp) (Finset.singleton_nonempty _) (by simp)
      simpa using hh
    by_cases hn : s.Nonempty
    · rw [Finset.sup_insert]
      have b : P (s.sup F) k :=
        ih F k hn (fun t ht => hf t (ht.trans (Finset.subset_insert ..)))
      cases k with
      | zero => exact e _ _ a b
      | succ k =>
        refine h _ _ _ a b ?_
        rw [← union_inter]
        apply ih (fun j => F i ∩ F j) k hn
        intro t ht hp hc
        have hm : i ∉ t := fun h => hi (ht h)
        have he := Finset.card_insert_of_notMem hm
        have f := hf (insert i t) (Finset.insert_subset_insert i ht) (Finset.insert_nonempty _ _) (by omega)
        have hd : k+1+1-(insert i t).card = k+1-t.card := by omega
        rw [hd, Finset.inf_insert] at f
        rw [intersection_inter t F (F i) hp]
        exact f
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using a

end SharpPeriods.Reducible
