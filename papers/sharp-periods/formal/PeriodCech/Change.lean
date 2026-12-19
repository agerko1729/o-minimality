module

public import PeriodCech.Faces
public import PeriodCech.Row

@[expose] public section

/-!
# The signed matrix of a change of chart indices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Change

variable {l m : ℕ} (f : Fin m → Fin l)

def place : Vertex m → Vertex l := Fin.cons 0 (fun i => (f i).succ)

@[simp] theorem at_zero : place f 0 = 0 := Fin.cons_zero _ _
@[simp] theorem at_chart (i : Fin m) : place f i.succ = (f i).succ := Fin.cons_succ _ _ _

@[simp] theorem zero_iff (v : Vertex m) : place f v = 0 ↔ v = 0 := by
  refine Fin.cases ?_ (fun c => ?_) v <;> simp

theorem image_active (s : Finset (Vertex m)) : Active (s.image (place f)) ↔ Active s := by
  constructor
  · rintro ⟨u,hu,hv⟩
    obtain ⟨v,h,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨v,h,mt (zero_iff f v).mpr hv⟩
  rintro ⟨v,h,hv⟩
  exact ⟨_,Finset.mem_image_of_mem _ h,mt (zero_iff f v).mp hv⟩

def target (j : Index m) := index _ ((image_active f _).mpr (active j))

@[simp] theorem set_target (j : Index m) : setAt (target f j) = (setAt j).image (place f) :=
  setAt_index _ _

@[simp] theorem target_single (c : Fin m) : target f (single c) = single (f c) :=
  setAt_injective (by simp)

def entry (i : Index l) (j : Index m) := Cube.send (place f) (setAt j) (setAt i)

theorem entry_support {i : Index l} {j : Index m} (h : entry f i j ≠ 0) :
    i = target f j ∧ level i = level j := by
  obtain ⟨he,hc⟩ := Cube.send_support _ _ _ h
  exact ⟨setAt_injective (he.trans (set_target _ _).symm),congrArg (· - 1) hc⟩

def weight (j : Index m) := entry f (target f j) j

@[simp] theorem weight_single (c : Fin m) : weight f (single c) = 1 := by
  simp [weight,entry]

theorem entry_eq (i : Index l) (j : Index m) :
    entry f i j = if i = target f j then weight f j else 0 := by
  split
  · subst i; rfl
  · rename_i h
    exact not_ne_iff.mp (fun he => h (entry_support f he).1)

end Change
end SharpPeriods.Cech
