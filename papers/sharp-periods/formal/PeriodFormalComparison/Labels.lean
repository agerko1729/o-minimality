module

public import PeriodFiltered.Pair
public import PeriodFormalComparison.Read

@[expose] public section

/-!
# Comparing the signs in the two total complexes
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Two equivalent index sets for the relative Čech diagram
-/

section Slots

open scoped Classical

namespace Pair

variable {m : ℕ}

abbrev Face (m : ℕ) := Koszul.Face (Fin m)
abbrev Vertex (m : ℕ) := Filtered.Product (Fin 2) (Face m)

def slots (i : Vertex m) : Finset (Cech.Vertex m) :=
  if i.1 = 1 then insert 0 (i.2.val.image Fin.succ) else i.2.val.image Fin.succ

theorem mem_zero (i : Vertex m) : 0 ∈ slots i ↔ i.1 = 1 := by
  by_cases h : i.1 = 1 <;> simp [slots,h,Finset.mem_image,Fin.succ_ne_zero]

theorem mem_next (i : Vertex m) (a : Fin m) : a.succ ∈ slots i ↔ a ∈ i.2.val := by
  by_cases h : i.1 = 1 <;> simp [slots,h,Finset.mem_image,Fin.succ_inj]

theorem active (i : Vertex m) : Cech.Active (slots i) := by
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr i.2.prop
  exact ⟨a.succ,(mem_next i a).mpr ha,a.succ_ne_zero⟩

def node (i : Vertex m) := Cech.index (slots i) (active i)

@[simp] theorem slots_node (i : Vertex m) : Cech.setAt (node i) = slots i := Cech.setAt_index _ _

theorem order (i j : Vertex m) : AlgebraicPairs.Le (node i) (node j) ↔ (Filtered.relative (Fin m)).below i j := by
  change Cech.setAt _ ⊆ Cech.setAt _ ↔ i.1 ≤ j.1 ∧ i.2.val ⊆ j.2.val
  rw [slots_node,slots_node]
  constructor
  · intro h
    have he : i.1 = 1 → j.1 = 1 := fun g => (mem_zero j).mp (h ((mem_zero i).mpr g))
    exact ⟨by omega,fun a ha => (mem_next j a).mp (h ((mem_next i a).mpr ha))⟩
  rintro ⟨hi,hj⟩
  refine Fin.cases (fun ha => ?_) (fun a ha => ?_)
  · rw [mem_zero] at ha ⊢
    omega
  · exact (mem_next j a).mpr (hj ((mem_next i a).mp ha))

theorem injective : Function.Injective (node (m := m)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨hi,ha⟩ := (order _ _).mp (show AlgebraicPairs.Le (node ⟨i,a⟩) (node ⟨j,b⟩) by rw [h])
  obtain ⟨hj,hb⟩ := (order _ _).mp (show AlgebraicPairs.Le (node ⟨j,b⟩) (node ⟨i,a⟩) by rw [h])
  have he : i = j := le_antisymm hi hj
  have hf : a = b := le_antisymm ha hb
  rw [he,hf]

theorem surjective : Function.Surjective (node (m := m)) := by
  intro i
  let U := Cech.setAt i
  let t := Finset.univ.filter fun a : Fin m => a.succ ∈ U
  have ht : t ≠ ∅ := by
    obtain ⟨b,hb,hz⟩ := Cech.active i
    exact Finset.nonempty_iff_ne_empty.mp ⟨b.pred hz,by simp [t,U,hb]⟩
  let j : Vertex m := ⟨if 0 ∈ U then 1 else 0,⟨t,ht⟩⟩
  refine ⟨j,Cech.setAt_injective ?_⟩
  rw [slots_node]
  refine Finset.ext (Fin.cases ?_ fun a => ?_)
  · rw [mem_zero]
    by_cases h : 0 ∈ U <;> simp [j,h,U] at *
  · rw [mem_next]
    simp [j,t,U]

def labels (m : ℕ) : Vertex m ≃ Cech.Index m := Equiv.ofBijective node ⟨injective,surjective⟩

end Pair

end Slots

/-!
## Adding one index with the same orientation in both conventions
-/

section Incidence

open scoped Classical

namespace Pair

variable {m : ℕ}

open Cech.Cube
variable {α : Type} [LinearOrder α]

theorem parity_eq (a : α) (s : Finset α) : parity s a = (Koszul.sign s a : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [parity,Koszul.sign]
  | @insert b s h ih =>
    rw [parity_insert h,ih]
    by_cases hb : b < a
    · rw [Koszul.sign_insert_lt h hb]
      simp [swapSign,hb]
    · rw [Koszul.sign_insert_ge s (le_of_not_gt hb)]
      simp [swapSign,hb]

theorem parity_next (s : Finset (Fin m)) (a : Fin m) :
    parity (s.image Fin.succ) a.succ = (Koszul.sign s a : ℂ) := by
  rw [← parity_eq,parity,parity,Finset.prod_image]
  · exact Finset.prod_congr rfl fun _ _ => by simp [swapSign]
  · exact (Fin.succ_injective m).injOn

theorem weight (x : Vertex m) (a : Fin m) :
    parity (slots x) a.succ = (-1:ℂ)^x.1.val * (Koszul.sign x.2.val a : ℂ) := by
  by_cases h : x.1 = 1
  · have he : (0 : Fin (m+1)) ∉ x.2.val.image Fin.succ := by simp
    rw [slots,ite_eq_left h,parity_insert he,parity_next,h]
    simp [swapSign]
  · have hz : x.1 = 0 := by omega
    rw [slots,ite_eq_right h,parity_next,hz]
    simp

theorem incidence [Fintype α] (s : Finset α) {a : α} (h : a ∉ s) :
    Koszul.incidence (insert a s) s = Koszul.sign s a := by
  unfold Koszul.incidence
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left (Finset.erase_insert h),Koszul.sign_insert]
  · intro b _ hb
    refine ite_eq_right fun he => ?_
    apply h
    rw [← he]
    exact Finset.mem_erase.mpr ⟨hb.symm,Finset.mem_insert_self _ _⟩
  simp

variable {x y : Vertex m}

theorem next_iff (a : Fin m) :
    slots y = insert a.succ (slots x) ↔ y.1 = x.1 ∧ y.2.val = insert a x.2.val := by
  constructor
  · intro he
    have hg : y.1 = 1 ↔ x.1 = 1 := by
      rw [← mem_zero,he,Finset.mem_insert,← mem_zero]
      simp [Ne.symm a.succ_ne_zero]
    refine ⟨by omega,Finset.ext fun b => ?_⟩
    rw [← mem_next y,he,Finset.mem_insert,Finset.mem_insert,mem_next,Fin.succ_inj]
  rintro ⟨hs,he⟩
  unfold slots
  rw [hs,he,Finset.image_insert]
  split <;> simp [Finset.insert_comm]

theorem zero_iff : slots y = insert 0 (slots x) ↔ y.1 = 1 ∧ y.2 = x.2 := by
  constructor
  · intro he
    refine ⟨(mem_zero y).mp (by rw [he]; simp),Subtype.ext (Finset.ext fun a => ?_)⟩
    rw [← mem_next y,← mem_next x,he,Finset.mem_insert]
    simp
  rintro ⟨hs,he⟩
  by_cases ha : x.1 = 1 <;> simp [slots,hs,he,ha]

end Pair

end Incidence

/-!
## Comparing the signs in the two total complexes
-/

section Signs

open scoped Classical

namespace Pair

variable {m : ℕ}

def orientation (x : Vertex m) : ℤ := if x.1=1 then Filtered.sign (Koszul.index (Fin m)) x.2 else 1

theorem square (x : Vertex m) : orientation x * orientation x = 1 := by
  unfold orientation
  split
  · simp [Filtered.sign,← mul_pow]
  · simp

variable {x y : Vertex m}

theorem inserted {a : Fin m} (hs : y.1=x.1) (he : y.2.val=insert a x.2.val) (h : a ∉ x.2.val) :
    (Filtered.relative (Fin m)).sign y x = Koszul.sign x.2.val a := by
  have hr : y.2 ≠ x.2 := by
    intro e
    rw [e] at he
    exact h (he.symm ▸ Finset.mem_insert_self _ _)
  change Filtered.coefficient _ _ _ _ = _
  rw [Filtered.coefficient,Filtered.vertical,Filtered.horizontal,ite_eq_left hs,ite_eq_right hr,add_zero]
  change Koszul.incidence _ _ = _
  rw [he,incidence _ h]

theorem adjacent (h : (Filtered.relative (Fin m)).sign y x ≠ 0) : Cech.Adj (node x) (node y) := by
  change Filtered.coefficient _ _ _ _ ≠ 0 at h
  by_cases hs : y.1=x.1
  · have he : Koszul.incidence y.2.val x.2.val ≠ 0 := by
      change (Koszul.index (Fin m)).sign y.2 x.2 ≠ 0
      simpa only [Filtered.coefficient,Filtered.vertical,Filtered.horizontal,hs,ite_true,Filtered.no_loop,
        mul_zero,ite_self,add_zero] using h
    obtain ⟨a,ha,hb⟩ := Koszul.incidence_face he
    refine ⟨a.succ,by rw [slots_node,mem_next,← hb]; exact Finset.notMem_erase _ _,?_⟩
    rw [slots_node,slots_node,next_iff,← hb,Finset.insert_erase ha]
    exact ⟨hs,rfl⟩
  have he : y.2=x.2 := by
    by_contra g
    simp [Filtered.coefficient,Filtered.vertical,Filtered.horizontal,hs,g] at h
  have hg : y.1=1 ∧ x.1=0 := by
    by_contra g
    simp [Filtered.coefficient,Filtered.vertical,Filtered.horizontal,hs,he,Filtered.arrow,Filtered.edge,g] at h
  refine ⟨0,by rw [slots_node,mem_zero,hg.2]; decide,?_⟩
  rw [slots_node,slots_node,zero_iff]
  exact ⟨hg.1,he⟩

theorem sign (x y : Vertex m) :
    ((Filtered.relative (Fin m)).sign y x : ℂ) * orientation x = orientation y * Cech.coefficient (node x) (node y) := by
  by_cases h : Cech.Adj (node x) (node y)
  swap
  · have hz : (Filtered.relative (Fin m)).sign y x = 0 := by_contra (fun he => h (adjacent he))
    simp [hz,Cech.coefficient_zero h]
  obtain ⟨a,ha,he⟩ := h
  cases a using Fin.cases with
  | zero =>
    rw [Cech.cone_weight ha he,mul_one]
    simp only [slots_node,mem_zero] at ha
    simp only [slots_node,zero_iff] at he
    have hx : x.1=0 := by omega
    change (Filtered.coefficient Filtered.arrow (Koszul.index (Fin m)) y x : ℂ) * orientation x = orientation y
    simp [Filtered.coefficient,Filtered.vertical,Filtered.horizontal,Filtered.arrow,Filtered.edge,orientation,hx,he.1,he.2]
  | succ a =>
    rw [Cech.coefficient_eq ha he,slots_node,weight]
    simp only [slots_node,mem_next] at ha
    simp only [slots_node,next_iff] at he
    rw [inserted he.1 he.2 ha]
    by_cases hx : x.1=1
    · have hz : (Koszul.index (Fin m)).sign y.2 x.2 ≠ 0 := by
        change Koszul.incidence _ _ ≠ 0
        rw [he.2,incidence _ ha]
        simp [Koszul.sign]
      have ht := ((Koszul.index (Fin m)).lower _ _ hz).2
      have hy : orientation y = -orientation x := by simp [orientation,he.1,hx,Filtered.sign,← ht,pow_succ]
      simp [hy,hx,mul_comm]
    · have hg : x.1=0 := by omega
      simp [orientation,he.1,hg]

def relative (m : ℕ) : Labels (Filtered.relative (Fin m)) m where
  e := labels m
  orientation := orientation
  square := square
  below _ _ := (order _ _).mpr
  back _ _ h := (order _ _).mp h.subset
  sign := sign

end Pair

end Signs

end
end SharpPeriods.FormalComparison
