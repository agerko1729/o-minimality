module

public import PeriodCech.Row

@[expose] public section

/-!
# Explicit horizontal filling in the relative Čech matrix
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Cube

variable {m : ℕ}

def liftRow (p : Vertex m) (u : Index m → ℂ) (i : Index m) := cone p (expand u) (setAt i)

theorem shear {s : Finset (Vertex m)} (hs : Active s) : Active (s.erase 0) := by
  obtain ⟨i,hi,hz⟩ := hs
  exact ⟨i,Finset.mem_erase.mpr ⟨hz,hi⟩,hz⟩

/-- Inside the relative part use the boundary vertex as pivot.
Outside it any available chart is a pivot when the augmentation
vanishes. -/
theorem liftRow_eq {u : Index m → ℂ} {p : Vertex m} (h : ∀ i, matrix u i = 0)
    (hp : p = 0 ∨ Outside u ∧ total u = 0) (i : Index m) :
    matrix (liftRow p u) i = u i := by
  have he : diff (expand u) ((setAt i).erase p) = 0 := by
    by_cases ha : Active ((setAt i).erase p)
    · simpa only [matrix_eq,setAt_index] using h (index _ ha)
    rcases hp with rfl | ⟨hv,hu⟩
    · exact (ha (shear (active i))).elim
    rcases not_active ha with he|he
    · rw [he,empty_row,hu]
    rw [he,hv.cone_row]
  have hz : cone p (diff (expand u)) (setAt i) = 0 := by simp [Cube.cone,he]
  have hh := contraction (expand u) p (setAt i)
  rw [hz,add_zero,expand_eq] at hh
  exact (restrict_diff (cone p (expand u)) i).trans hh

theorem liftRow_support {u : Index m → ℂ} {p : Vertex m} {i : Index m} (h : liftRow p u i ≠ 0) :
    ∃ j, u j ≠ 0 ∧ p ∉ setAt j ∧ setAt i = insert p (setAt j) := by
  have hp : p ∈ setAt i := by
    by_contra he
    simp [liftRow,Cube.cone,he] at h
  have hs : Active ((setAt i).erase p) := by
    by_contra he
    simp [liftRow,Cube.cone,hp,expand,he] at h
  refine ⟨index _ hs,?_,by simp,by simp [hp]⟩
  intro hz
  simp [liftRow,Cube.cone,hp,expand,hs,hz] at h
end SharpPeriods.Cech
