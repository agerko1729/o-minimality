module

public import PeriodAffineSphere.Slot

@[expose] public section

/-!
# Vanishing by the quadric relation at the equator
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Function

variable (K : Type) [CommRing K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}
  (y : Fin (n+1) → R)

def squares : Word R n := fun i => y i.succ ^ 2

def kernel := constant K (Fin.cons 0 (squares y)) 0

theorem mem_kernel (a : R) : a ∈ kernel K y ↔ symbol K (Fin.cons a (squares y)) = 0 := by
  change symbol K (update (Fin.cons 0 (squares y)) 0 a) = 0 ↔ _
  rw [Fin.update_cons_zero]

theorem successor (i : Fin n) : y i.succ ∈ kernel K y := by
  rw [mem_kernel]
  let v : Word R (n+1) := Fin.cons (y i.succ) (squares y)
  have hz : y i.succ ∈ constant K v i.succ := by
    change slot K v i.succ _ = 0
    simpa only [v,Fin.cons_zero] using slot_repeat K v i.succ (Fin.succ_ne_zero i).symm
  have he := (constant K v i.succ).pow_mem hz 2
  change slot K v i.succ (y i.succ ^ 2) = 0 at he
  rw [← show v i.succ = y i.succ ^ 2 from Fin.cons_succ _ _ _,slot_at] at he
  exact he

/-- At the equator we avoid division by the first coordinate.
Replacing a different slot by the sum of the squares
isolates the required term by alternation. -/
theorem initial (hy : ∑ i, y i ^ 2 = 1) (hn : 0 < n) : y 0 ∈ kernel K y := by
  rw [mem_kernel]
  let v : Word R (n+1) := Fin.cons (y 0) (squares y)
  let j : Fin n := ⟨0,hn⟩
  have h0 : y 0 ∈ constant K v j.succ := by
    change slot K v j.succ _ = 0
    simpa only [v,Fin.cons_zero] using slot_repeat K v j.succ (Fin.succ_ne_zero j).symm
  have h : ∀ i, i ≠ j.succ → slot K v j.succ (y i ^ 2) = 0 := by
    intro i
    induction i using Fin.cases with
    | zero => exact fun _ => (constant K v j.succ).pow_mem h0 _
    | succ i => intro hi; simpa only [v,Fin.cons_succ,squares] using slot_repeat K v j.succ hi
  have he := congrArg (slot K v j.succ) hy
  rw [map_sum,Finset.sum_eq_single j.succ (fun i _ hi => h i hi) (by simp),slot_one] at he
  rw [← show v j.succ = y j.succ ^ 2 from Fin.cons_succ _ _ _,slot_at] at he
  exact he
end SharpPeriods.AlgSphere
