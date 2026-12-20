module

public import PeriodRationalHodge

@[expose] public section

/-!
# Opposed filtrations on the associated graded of a finite weight filtration
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

/-- The two descending filtrations may be independent. Over the rationals the
second is the complex conjugate of the first. The grade indexed by n has
weight k n. Empty grades can be inserted to align two filtrations. -/
structure Opposed (V : Type) [AddCommGroup V] [Module ℂ V] (l : ℕ) (k : ℕ → ℤ) where
  W : ℕ → Submodule ℂ V
  F : ℤ → Submodule ℂ V
  G : ℤ → Submodule ℂ V
  first : W 0 = ⊥
  last : W l = ⊤
  inc : ∀ n < l, W n ≤ W (n+1)
  order : ∀ n, n+1 < l → k n < k (n+1)
  down : Antitone F
  other : Antitone G
  top : ∃ a, F a = ⊤
  bot : ∃ b, F b = ⊥
  spans : ∀ n < l, ∀ p, W (n+1) ≤ (F p ⊓ W (n+1)) ⊔ (G (k n+1-p) ⊓ W (n+1)) ⊔ W n
  disjoint : ∀ n < l, ∀ p, ∀ a ∈ F p ⊓ W (n+1), ∀ b ∈ G (k n+1-p) ⊓ W (n+1),
    a + b ∈ W n → a ∈ W n

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {l : ℕ} {k : ℕ → ℤ}

variable (H : Opposed V l k)

def other (p : ℤ) : ℕ → Submodule ℂ V
  | 0 => ⊥
  | n+1 => (H.G (k n+1-p) ⊓ H.W (n+1)) ⊔ other p n

theorem lower (p : ℤ) (n : ℕ) (h : n < l) :
    H.G (k n-p) ⊓ H.W n ≤ other H p n := by
  cases n with
  | zero => rw [H.first,inf_bot_eq]; exact bot_le
  | succ m =>
    have he := H.order m h
    exact (inf_le_inf_right _ (H.other (by omega))).trans le_sup_left

theorem below (p : ℤ) (n : ℕ) (h : n ≤ l) : other H p n ≤ H.W n := by
  induction n with
  | zero => exact bot_le
  | succ m ih => exact sup_le inf_le_right ((ih (by omega)).trans (H.inc m (by omega)))

theorem splits (p : ℤ) (n : ℕ) (h : n ≤ l) :
    H.W n ≤ H.F p ⊓ H.W n ⊔ other H p n := by
  induction n with
  | zero => rw [H.first]; exact bot_le
  | succ m ih =>
    have e := H.inc m (by omega)
    refine (H.spans m (by omega) p).trans (sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right)) ?_)
    exact (ih (by omega)).trans (sup_le_sup (inf_le_inf_left _ e) le_sup_right)

theorem separates (p : ℤ) (n : ℕ) (h : n ≤ l) : Disjoint (H.F p) (other H p n) := by
  induction n with
  | zero => exact disjoint_bot_right
  | succ m ih =>
    apply Submodule.disjoint_def.mpr
    intro a ha ho
    obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp ho
    have h' : m < l := by omega
    have co := below H p m h'.le hc
    have eq : a + -b = c := by rw [← he]; abel
    have lo := H.disjoint m h' p a ⟨ha,below H p (m+1) h ho⟩ (-b)
      (Submodule.neg_mem _ hb) (eq.symm ▸ co)
    have bl : b ∈ H.W m := by
      rw [show b = a - c by rw [← he,add_sub_cancel_right]]
      exact (H.W m).sub_mem lo co
    have bo : b ∈ other H p m := lower H p m h' ⟨H.other (by omega) hb.1,bl⟩
    exact Submodule.disjoint_def.mp (ih h'.le) a ha (he ▸ (other H p m).add_mem bo hc)

end SharpPeriods.MixedStrictness
