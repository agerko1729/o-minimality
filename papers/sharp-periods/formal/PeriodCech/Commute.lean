module

public import PeriodCech.Change
public import PeriodCech.Incoming

@[expose] public section

/-!
# The index map commutes with the relative differential and augmentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Change

variable {l m : ℕ} (f : Fin m → Fin l)

theorem sum_drop (j : Index m) (g : Index m → ℂ) :
    (∑ a, coefficient a j * g a) = ∑ v : Removable j, Cube.parity (setAt j) v.val * g (drop j v) := by
  rw [← incoming_sum j (fun a _ => g a)]
  simp only [← Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => congrArg (fun u => u * g a) (weight_sum a j).symm)

theorem commute (i : Index l) (j : Index m) :
    (∑ b, coefficient i b * entry f b j) = ∑ a, coefficient a j * entry f i a := by
  change matrix (fun b => Cube.send (place f) (setAt j) (setAt b)) i = _
  rw [restrict_diff,Cube.send_diff,sum_drop]
  let p := fun v => Active ((setAt j).erase v)
  let g := fun v => Cube.parity (setAt j) v * Cube.send (place f) ((setAt j).erase v) (setAt i)
  have hz (v) (hv : ¬ p v) : g v = 0 := by
    dsimp only [g]
    apply mul_eq_zero_of_right
    by_contra he
    have h := (Cube.send_support _ _ _ he).1
    exact hv ((image_active f _).mp (h ▸ active i))
  have hd : ∑ v ∈ (setAt j).filter p, g v = ∑ v : Removable j, g v.val :=
    Finset.sum_subtype _ (fun _ => Finset.mem_filter) g
  have he : ∑ v ∈ setAt j, g v = ∑ v : Removable j, g v.val := by
    rw [← hd,Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    change g v = if p v then g v else 0
    by_cases h : p v
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,hz _ h]
  simpa only [entry,setAt_drop] using he

theorem zero_level {j : Index m} (hj : level j = 0) : ∃ c, single c = j := by
  have h := level_eq j
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (show (setAt j).card = 1 by omega)
  have hv := active j
  rw [hu] at hv
  have hh : u ≠ 0 := by simpa [Active] using hv
  obtain ⟨a,rfl⟩ := Fin.exists_succ_eq.mpr hh
  exact ⟨a,setAt_injective ((setAt_single _).trans hu.symm)⟩

theorem augment (j : Index m) : ∑ i : Fin l, entry f (single i) j = if level j = 0 then 1 else 0 := by
  by_cases hj : level j = 0
  · obtain ⟨a,rfl⟩ := zero_level hj
    simp [entry_eq,single_injective.eq_iff]
  rw [ite_eq_right hj]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_contra he
  exact hj ((entry_support f he).2.symm.trans (level_single _))

end Change
end SharpPeriods.Cech
