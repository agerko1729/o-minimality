module

public import PeriodCriterion.Exponential

@[expose] public section

/-!
# Keeping the exponential graph at format two and degree one
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Triangular Extension

variable {B L T : Assignment} {F D n : ℕ} {X : Set (RealSpace n)}

def shift (B : Assignment) : Assignment := fun n X F D =>
  n ≤ F ∧ Cost B n X (F+1) D

theorem original_cost (h : Cost (shift B) n X F D) : Cost B n X (F+1) D := by
  have hu : ∀ n Y a b, shift B n Y a b → Cost B n Y (a+1) (1*b) :=
    fun _ _ _ _ hx => by simpa using hx.2
  simpa using change_generators (fun _ => 1) (fun _ => 1) monotone_const monotone_const
    (fun _ => le_rfl) hu h

theorem shift_sharp {H : ℕ → ℕ} (h : Sharp L B H) (hc : Conservative L T)
    (ha : ∀ n X F D, T n X F D → shift B n X F D) :
    Sharp T (shift B) (H ∘ Nat.succ) := by
  refine ⟨fun _ _ hu => h.mono (Nat.succ_le_succ hu),fun _ _ _ _ hx =>
    arity_le (fun _ _ _ _ hh => hh.1) hx,fun _ _ _ hx => h.zero _ _ _ (original_cost hx),
    fun _ _ _ _ hx => Cost.atom (ha _ _ _ _ hx),?_,?_⟩
  · intro n X F D hx
    obtain ⟨_,_,hX⟩ := h.conservative.cost hx.2
    exact hc.cost hX
  intro n m F D Y hm hy
  obtain ⟨k,hk,P,hp⟩ := h.cells n m (F+1) D Y hm (fun i => original_cost (hy i))
  exact ⟨k,hk,P,fun i => Cost.atom ⟨h.arity _ _ _ _ (hp i),(hp i).enlarge (by simp) le_rfl⟩⟩

def withExp (L : Assignment) := adjoin L (Exponential 2)

theorem exponential {A : Assignment} {H : ℕ → ℕ} (h : Sharp L A H) :
    ∃ B J, Sharp (withExp L) B J ∧ (Primrec H → Primrec J) := by
  obtain ⟨B,J,hB,hp⟩ := exp_extend h
  have hc : Conservative (adjoin A (Exponential 3)) (withExp L) := by
    rintro _ _ _ _ (hx | hx)
    · obtain ⟨_,_,hg⟩ := h.conservative.cost hx
      exact ⟨_,_,Cost.atom (.inl hg)⟩
    · cases hx
      exact ⟨2,1,Cost.atom (.inr .graph)⟩
  refine ⟨shift B,J ∘ Nat.succ,shift_sharp hB hc ?_,fun p => (hp p).comp .succ⟩
  rintro n X F D (hx | hx)
  · have ht := exact_cost h.generators hx
    exact ⟨h.arity _ _ _ _ ht,(hB.generators _ _ _ _ (.inl ht)).enlarge (by omega) le_rfl⟩
  · cases hx
    exact ⟨le_rfl,hB.generators _ _ _ _ (.inr .graph)⟩

end SharpPeriods.Criterion
