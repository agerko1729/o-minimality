module

public import PeriodCech.Change

@[expose] public section

/-!
# Refinement signs are the signs of the induced permutations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cube

variable {α β : Type} [LinearOrder α] [LinearOrder β] (f : α → β)

/-- One factor of minus one per inversion of the restricted
permutation. -/
def inversion (a b : α) := if a < b then swapSign (f b) (f a) else 1

def orientation (s : Finset α) := ∏ a ∈ s, ∏ b ∈ s, inversion f a b

theorem orientation_insert {s : Finset α} {a : α} (ha : ∀ b ∈ s, a < b)
    (hs : InjOn f s) : orientation f (insert a s) = parity (s.image f) (f a) * orientation f s := by
  have hi : a ∉ s := fun h => lt_irrefl _ (ha _ h)
  unfold orientation
  rw [Finset.prod_insert hi,Finset.prod_insert hi,
    show inversion f a a = 1 from ite_eq_right (lt_irrefl _),one_mul,parity,Finset.prod_image hs]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun b hb => ite_eq_left (ha _ hb))) ?_
  refine Finset.prod_congr rfl (fun b hb => ?_)
  rw [Finset.prod_insert hi,show inversion f b a = 1 from ite_eq_right (not_lt.mpr (ha _ hb).le),one_mul]

theorem orientation_sq (s : Finset α) : orientation f s * orientation f s = 1 := by
  simp only [orientation,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun a _ => Finset.prod_eq_one fun b _ => ?_)
  by_cases h : a < b <;> simp [inversion,h]

theorem send_image (s : Finset α) (hs : InjOn f s) : send f s (s.image f) = orientation f s := by
  induction s using Finset.induction_on_min with
  | empty => simp [orientation]
  | insert a s ha ih =>
    have hu : InjOn f s := hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    have hv : f a ∉ s.image f := by
      intro he
      obtain ⟨b,hb,he⟩ := Finset.mem_image.mp he
      exact (ha _ hb).ne' (hs (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) he)
    rw [send_insert f ha,Finset.image_insert,cone,ite_eq_left (Finset.mem_insert_self _ _),
      parity_self,Finset.erase_insert hv,ih hu,orientation_insert f ha hu]

theorem send_value (s : Finset α) :
    send f s (s.image f) = if InjOn f s then orientation f s else 0 := by
  by_cases h : InjOn f s
  · rw [ite_eq_left h,send_image f s h]
  rw [ite_eq_right h]
  by_contra he
  exact h (Finset.card_image_iff.mp (send_support _ _ _ he).2)

end Cube

theorem Change.weight_eq {m l : ℕ} (f : Fin m → Fin l) (j : Index m) :
    Change.weight f j = if InjOn (Change.place f) (setAt j) then Cube.orientation (Change.place f) (setAt j) else 0 := by
  unfold weight entry
  rw [set_target,Cube.send_value]
end SharpPeriods.Cech
