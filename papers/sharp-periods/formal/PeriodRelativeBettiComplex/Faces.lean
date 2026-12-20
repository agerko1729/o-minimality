module

public import PeriodRelativeBettiComplex.Alternating
public import PeriodRelativeBettiComplex.Contract
public import PeriodRelativeBettiComplex.Morphism

@[expose] public section

/-!
# Simplicial face cancellations and the extra degeneracy
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

variable {A B C : Complex}

theorem cancellation (n : ℕ) (u : Fin n → Map B C) (v : Fin (n+1) → Map A B)
    (h : ∀ (i j : Fin n), i ≤ j → ∀ x, u i (v j.succ x) = u j (v i.castSucc x)) (x : A.V) :
    alternating u (alternating v x) = 0 := by
  induction n with
  | zero => exact alternate_zero _ _
  | succ n ih =>
    let u' := fun i : Fin n => u i.succ
    let v' := fun i : Fin (n+1) => v i.succ
    have h' := ih u' v' (fun i j e => h i.succ j.succ (by simpa using e))
    have h₀ : alternating u (v 0 x) = u 0 (alternating v' x) := by
      simp only [alternate,map_sum,map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (sign i.val • ·) (h 0 i (Fin.zero_le _) x).symm
    rw [alternate_next v,Map.sub,h₀,alternate_next u]
    change u 0 (alternating v' x) - (u 0 (alternating v' x) - alternating u' (alternating v' x)) = 0
    rw [sub_sub_cancel,h']

structure Faces where
  obj : ℕ → Complex
  face : ∀ n, Fin (n+1) → Map (obj (n+1)) (obj n)
  law : ∀ n (i j : Fin (n+1)), i ≤ j → ∀ x, face n i (face (n+1) j.succ x) =
    face n j (face (n+1) i.castSucc x)

namespace Faces

variable (F : Faces)

abbrev rows : Rows := ⟨F.obj,fun n => alternating (F.face n),
  fun n x => cancellation (n+1) (F.face n) (F.face (n+1)) (F.law n) x⟩

def hom {G : Faces} (a : ∀ i, Map (F.obj i) (G.obj i))
    (h : ∀ n i x, G.face n i (a (n+1) x) = a n (F.face n i x)) : F.rows.Hom G.rows :=
  ⟨a,fun n x => alternate_natural (a (n+1)) (a n) (h n) x⟩

/-- A split augmentation contracts the entire complex. -/
theorem split (a : ∀ i, Map (F.obj i) (F.obj (i+1)))
    (h₀ : ∀ i x, F.face i 0 (a i x) = x)
    (hs : ∀ i (j : Fin (i+1)) x, F.face (i+1) j.succ (a (i+1) x) = a i (F.face i j x)) :
    F.rows.total.Acyclic := by
  refine F.rows.contract a fun i x => ?_
  cases i with
  | zero => exact (alternate_one _ _).trans (h₀ _ _)
  | succ i =>
    change alternating (F.face (i+1)) (a (i+1) x) + a i (alternating (F.face i) x) = x
    rw [alternate_next,h₀,alternate_natural _ _ (hs i),sub_add_cancel]

end Faces

end SharpPeriods.Hyperdescent
