module

public import PeriodCech.Orientation

@[expose] public section

/-!
# Deletion and signed refinement commute on the augmented complex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cube

variable {α β : Type} [LinearOrder α] [LinearOrder β] (f : α → β)

theorem parity_least {s : Finset α} {i : α} (h : ∀ b ∈ s, i < b) : parity s i = 1 :=
  Finset.prod_eq_one (fun b hb => ite_eq_right (not_lt.mpr (h b hb).le))

omit [LinearOrder α] in
theorem cone_scale (s : Finset α) (u : α → Row β) (c : α → ℂ) (b : β) (t : Finset β) :
    cone b (fun x => ∑ a ∈ s, c a * u a x) t = ∑ a ∈ s, c a * cone b (u a) t := by
  by_cases hb : b ∈ t
  · simp only [cone,hb,ite_true,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => mul_left_comm _ _ _)
  simp [cone,hb]

/-- The signed map on ordered sets commutes with deletion,
also when some vertices have the same image. -/
theorem send_diff [Fintype β] (s : Finset α) (t : Finset β) :
    diff (send f s) t = ∑ a ∈ s, parity s a * send f (s.erase a) t := by
  induction s using Finset.induction_on_min generalizing t with
  | empty => simp [diff,erase]
  | insert a s ha ih =>
    have hi : a ∉ s := fun h => lt_irrefl _ (ha _ h)
    have he (b : α) (hb : b ∈ s) : parity (insert a s) b * send f ((insert a s).erase b) t =
        -(parity s b * cone (f a) (send f (s.erase b)) t) := by
      have hlt := ha b hb
      have hsub : ∀ c ∈ s.erase b, a < c := fun _ hh => ha _ (Finset.mem_of_mem_erase hh)
      rw [parity_insert hi,swapSign,ite_eq_left hlt,Finset.erase_insert_of_ne hlt.ne,send_insert f hsub]
      ring
    have hc := contraction (send f s) (f a) t
    rw [show diff (send f s) = fun x => ∑ b ∈ s, parity s b * send f (s.erase b) x from funext ih,
      cone_scale] at hc
    rw [send_insert f ha,Finset.sum_insert hi,parity_self,parity_least ha,one_mul,Finset.erase_insert hi,
      Finset.sum_congr rfl he,Finset.sum_neg_distrib,← sub_eq_add_neg]
    exact eq_sub_iff_add_eq.mpr hc

end Cube
end SharpPeriods.Cech
