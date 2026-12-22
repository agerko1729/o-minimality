module

public import Speissegger.CompactPaths.Monotone
public import Mathlib.Data.Finset.Card

/-! # A uniform number of subdivisions, with positive lengths throughout -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.CompactPaths

set_option autoImplicit false

def Tree (P : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → Prop
  | 0,a,b => P a b
  | n+1,a,b => ∃ r ∈ Ioo a b, Tree P n a r ∧ Tree P n r b

variable {P : ℝ → ℝ → Prop} {a b : ℝ}

theorem tree_empty (n : ℕ) (h : a < b)
    (good : ∀ x y, a ≤ x → x < y → y ≤ b → P x y) : Tree P n a b := by
  induction n generalizing a b with
  | zero => exact good a b le_rfl h le_rfl
  | succ n ih =>
    obtain ⟨t,h₁,h₂⟩ := exists_between h
    exact ⟨t,⟨h₁,h₂⟩,ih h₁ (fun _ _ hx hxy hy => good _ _ hx hxy (hy.trans h₂.le)),
      ih h₂ (fun _ _ hx hxy hy => good _ _ (h₁.le.trans hx) hxy hy)⟩

theorem tree_bounds (n : ℕ) (S : Finset ℝ) (hcard : S.card ≤ n) (h : a < b)
    (good : ∀ x y, a ≤ x → x < y → y ≤ b → (∀ r ∈ Ioo x y, r ∉ S) → P x y) :
    Tree P n a b := by
  classical
  induction n generalizing a b S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact good _ _ le_rfl h le_rfl (by simp [he])
  | succ n ih =>
    by_cases he : ∃ t ∈ Ioo a b, t ∈ S
    · obtain ⟨t,ht,hm⟩ := he
      have hc : (S.erase t).card ≤ n := by rw [Finset.card_erase_of_mem hm]; omega
      refine ⟨t,ht,ih _ hc ht.1 ?_,ih _ hc ht.2 ?_⟩
      · intro x y hx hxy hy hn
        refine good x y hx hxy (hy.trans ht.2.le) ?_
        exact fun r hr hs => hn r hr (Finset.mem_erase.mpr ⟨(hr.2.trans_le hy).ne,hs⟩)
      intro x y hx hxy hy hn
      refine good x y (ht.1.le.trans hx) hxy hy ?_
      exact fun r hr hs => hn r hr (Finset.mem_erase.mpr ⟨(hx.trans_lt hr.1).ne',hs⟩)
    apply tree_empty (n+1) h
    intro x y hx hxy hy
    exact good x y hx hxy hy (fun r hr hs => he ⟨r,⟨hx.trans_lt hr.1,hr.2.trans_le hy⟩,hs⟩)

end Speissegger.CompactPaths
