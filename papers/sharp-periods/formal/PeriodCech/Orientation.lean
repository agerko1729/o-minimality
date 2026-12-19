module

public import PeriodCech.Cube

@[expose] public section

/-!
# Ordered orientation of a map on chart vertices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cube

variable {α β : Type} [LinearOrder α] [LinearOrder β] (f : α → β)

/-- Map an oriented ordered simplex on indices. Repeated
image vertices give zero. -/
def send (s : Finset α) : Row β :=
  if h : s.Nonempty then
    let v := s.min' h
    cone (f v) (send (s.erase v))
  else fun t => if t = ∅ then 1 else 0
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.min'_mem _ _)

@[simp] theorem send_empty (t : Finset β) :
    send f ∅ t = if t = ∅ then 1 else 0 := by rw [send,dite_eq_right (by simp)]

variable {a : α} {s : Finset α}

theorem send_insert (ha : ∀ b ∈ s, a < b) :
    send f (insert a s) = cone (f a) (send f s) := by
  have hi : a ∉ s := fun h => lt_irrefl _ (ha _ h)
  have hn : (insert a s).Nonempty := Finset.insert_nonempty _ _
  have he : (insert a s).min' hn = a := le_antisymm (Finset.min'_le _ _ (by simp))
    (Finset.le_min' _ _ _ (fun b hb => (Finset.mem_insert.mp hb).elim (fun h => h.ge) (fun h => (ha b h).le)))
  rw [send,dite_eq_left hn]
  simp only [he,Finset.erase_insert hi]

@[simp] theorem send_single (a : α) (t : Finset β) :
    send f {a} t = if t = {f a} then 1 else 0 := by
  rw [show ({a} : Finset α) = insert a ∅ from rfl,send_insert f (by simp),cone,send_empty]
  by_cases ht : t = {f a}
  · simp [ht,parity]
  by_cases h : f a ∈ t
  · have he : t.erase (f a) ≠ ∅ := by
      intro hz; apply ht; rw [← Finset.insert_erase h,hz]; rfl
    simp [ht,h,he]
  simp [ht,h]

theorem send_support (s : Finset α) (t : Finset β) (h : send f s t ≠ 0) :
    t = s.image f ∧ t.card = s.card := by
  induction s using Finset.induction_on_min generalizing t with
  | empty =>
    have ht : t = ∅ := by by_contra ha; simp [ha] at h
    simp [ht]
  | insert a s ha ih =>
    rw [send_insert f ha,cone] at h
    have hu : f a ∈ t := by by_contra hn; simp [hn] at h
    have hh : send f s (t.erase (f a)) ≠ 0 := by intro he; simp [hu,he] at h
    obtain ⟨he,hc⟩ := ih _ hh
    refine ⟨by rw [Finset.image_insert,← he,Finset.insert_erase hu],?_⟩
    have hi : a ∉ s := fun h' => lt_irrefl _ (ha _ h')
    rw [Finset.card_insert_of_notMem hi,← hc,Finset.card_erase_add_one hu]

end Cube
end SharpPeriods.Cech
