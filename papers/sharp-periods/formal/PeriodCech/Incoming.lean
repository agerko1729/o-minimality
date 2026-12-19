module

public import PeriodCech.Shape

@[expose] public section

/-!
# Ordered vertex deletions enumerate exactly the incoming arrows
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

variable {m : ℕ}

abbrev Removable (j : Index m) := {v // v ∈ setAt j ∧ Active ((setAt j).erase v)}

def drop (j : Index m) (v : Removable j) := index _ v.2.2

@[simp] theorem setAt_drop (j : Index m) (v : Removable j) : setAt (drop j v) = (setAt j).erase v.val :=
  setAt_index _ _

theorem drop_adj (j : Index m) (v : Removable j) : Adj (drop j v) j :=
  ⟨v.val,by simp,by simp [v.2.1]⟩

def deletion (j : Index m) (v : Removable j) : (shape m).Edge (drop j v) j :=
  ⟨0,by simp [drop_adj]⟩

theorem deletion_weight (j : Index m) (v : Removable j) :
    (shape m).weight _ _ (deletion j v) = Cube.parity (setAt j) v.val := by
  change coefficient (drop j v) j = _
  rw [coefficient_eq (a := v.val) (by simp) (by simp [v.2.1]),setAt_drop,Cube.parity_erase]

theorem edge_unique {i j : Index m} (e f : (shape m).Edge i j) : e = f := by
  apply Fin.ext
  have he := e.isLt
  have hf := f.isLt
  simp only [shape,adj e,ite_true] at he hf
  omega

abbrev Incoming (j : Index m) := Σ i : Index m, (shape m).Edge i j

def edgeOf (j : Index m) (v : Removable j) : Incoming j := ⟨drop j v,deletion j v⟩

theorem edgeOf_bijective (j : Index m) : Function.Bijective (edgeOf j) := by
  constructor
  · intro a b he
    apply Subtype.ext
    have hs := congrArg (fun e : Incoming j => setAt e.1) he
    simp only [edgeOf,setAt_drop] at hs
    by_contra h
    have hb : a.val ∈ (setAt j).erase b.val := Finset.mem_erase.mpr ⟨h,a.2.1⟩
    rw [← hs] at hb
    exact Finset.notMem_erase _ _ hb
  rintro ⟨i,e⟩
  obtain ⟨a,ha,he⟩ := adj e
  have hv : (setAt j).erase a = setAt i := by simp [he,ha]
  let v : Removable j := ⟨a,by simp [he],hv.symm ▸ active i⟩
  refine ⟨v,?_⟩
  have hu : drop j v = i := setAt_injective ((setAt_drop j v).trans hv)
  have aux (l t : Index m) (h : l = t) (f : (shape m).Edge l j) (g : (shape m).Edge t j) :
      (⟨l,f⟩ : Incoming j) = ⟨t,g⟩ := by subst t; rw [edge_unique f g]
  exact aux _ _ hu _ _

theorem incoming_sum (j : Index m) (g : ∀ i, (shape m).Edge i j → ℂ) :
    (∑ i, ∑ e, (shape m).weight i j e * g i e) =
    ∑ v : Removable j, Cube.parity (setAt j) v.val * g (drop j v) (deletion j v) := by
  let f (z : Incoming j) := (shape m).weight z.1 j z.2 * g z.1 z.2
  let E := Equiv.ofBijective (edgeOf j) (edgeOf_bijective j)
  have h (v : Removable j) : f (E v) = Cube.parity (setAt j) v.val * g (drop j v) (deletion j v) :=
    congrArg (fun x => x * g (drop j v) (deletion j v)) (deletion_weight j v)
  exact (Fintype.sum_sigma f).symm.trans ((Equiv.sum_comp E f).symm.trans (Finset.sum_congr rfl (fun i _ => h i)))
end SharpPeriods.Cech
