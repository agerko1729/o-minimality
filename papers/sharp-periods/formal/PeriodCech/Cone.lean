module

public import PeriodCech.Parity

@[expose] public section

/-!
# The elementary identities for deletion and insertion
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cube

variable {α : Type} [LinearOrder α]

abbrev Row (α : Type) := Finset α → ℂ

def erase (i : α) (u : Row α) (s : Finset α) : ℂ :=
  if i ∈ s then 0 else parity s i * u (insert i s)

def cone (i : α) (u : Row α) (s : Finset α) : ℂ :=
  if i ∈ s then parity s i * u (s.erase i) else 0

theorem erase_erase (i j : α) (u : Row α) (s : Finset α) :
    erase i (erase j u) s = - erase j (erase i u) s := by
  by_cases h : i = j
  · subst j; simp [erase]
  by_cases hi : i ∈ s
  · simp [erase,hi]
  by_cases hj : j ∈ s
  · simp [erase,hj]
  simp only [erase,hi,hj,ite_false,Finset.mem_insert,h,Ne.symm h,or_false,parity_insert hi,parity_insert hj]
  rw [swap_ne h,Finset.insert_comm i j]
  ring

theorem erase_cone (i j : α) (u : Row α) (s : Finset α) :
    erase i (cone j u) s + cone j (erase i u) s = if i = j then u s else 0 := by
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ s
    · simp [erase,cone,hi,← mul_assoc]
    simp [erase,cone,hi,← mul_assoc]
  by_cases hi : i ∈ s
  · simp [erase,cone,hi,h]
  by_cases hj : j ∈ s
  · have he : (insert i s).erase j = insert i (s.erase j) := by
      ext a
      simp only [Finset.mem_erase,Finset.mem_insert]
      grind
    simp only [erase,cone,h,hi,hj,ite_true,ite_false,Finset.mem_insert,or_true,Finset.mem_erase,and_false,
      parity_insert hi,parity_off hj,he]
    rw [swap_ne h]
    ring
  simp [erase,cone,h,Ne.symm h,hj]

end Cube
end SharpPeriods.Cech
