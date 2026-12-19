module

public import PeriodCech.Parity

@[expose] public section

/-!
# The ordered intersections of a cover with its relative cone
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

variable {m : ℕ}

abbrev Vertex (m : ℕ) := Fin (m+1)

/-- Vertex zero indicates the relative part. Every index
contains at least one chart vertex. -/
def Active (s : Finset (Vertex m)) := ∃ i ∈ s, i ≠ 0

abbrev Sets (m : ℕ) := {s : Finset (Vertex m) // Active s}
abbrev Index (m : ℕ) := Fin (Fintype.card (Sets m))

def setAt (i : Index m) := ((Fintype.equivFin (Sets m)).symm i).val

def index (s : Finset (Vertex m)) (h : Active s) : Index m := Fintype.equivFin (Sets m) ⟨s,h⟩

theorem active (i : Index m) : Active (setAt i) := ((Fintype.equivFin (Sets m)).symm i).2

@[simp] theorem setAt_index (s : Finset (Vertex m)) (h : Active s) : setAt (index s h) = s := by
  simp [index,setAt]

theorem setAt_injective : Function.Injective (setAt : Index m → _) :=
  Subtype.val_injective.comp (Fintype.equivFin (Sets m)).symm.injective

@[simp] theorem index_setAt (i : Index m) : index (setAt i) (active i) = i :=
  setAt_injective (setAt_index _ _)

theorem Active.mono {s t : Finset (Vertex m)} (h : Active s) (he : s ⊆ t) : Active t := by
  obtain ⟨i,hi,hz⟩ := h
  exact ⟨i,he hi,hz⟩

theorem Active.pos {s : Finset (Vertex m)} (h : Active s) : 0 < s.card :=
  Finset.card_pos.mpr ⟨_,h.choose_spec.1⟩

theorem not_active {s : Finset (Vertex m)} (h : ¬ Active s) : s = ∅ ∨ s = {0} := by
  by_cases he : 0 ∈ s
  · right
    ext i
    simp only [Finset.mem_singleton]
    exact ⟨fun hi => by_contra (fun hn => h ⟨i,hi,hn⟩),fun hi => hi.symm ▸ he⟩
  left
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => h ⟨i,hi,fun hz => he (hz ▸ hi)⟩)

def level (i : Index m) := (setAt i).card - 1

theorem level_eq (i : Index m) : level i + 1 = (setAt i).card := by
  have := (active i).pos
  unfold level
  omega

def Adj (i j : Index m) := ∃ a ∉ setAt i, setAt j = insert a (setAt i)

theorem Adj.order {i j : Index m} (h : Adj i j) : level j = level i+1 := by
  have h₁ := level_eq i
  have h₂ := level_eq j
  obtain ⟨a,ha,he⟩ := h
  rw [he,Finset.card_insert_of_notMem ha] at h₂
  omega

theorem Adj.subset {i j : Index m} (h : Adj i j) : setAt i ⊆ setAt j := by
  obtain ⟨a,_,he⟩ := h
  rw [he]
  exact Finset.subset_insert _ _
end SharpPeriods.Cech
