module

public import PeriodRelativeBettiLadder.Ladder

@[expose] public section

/-!
# The weighted matrix entries of a pair diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory

variable {N : ℕ} {C : Type*} [Category.{0} C] {V : Type} [AddCommGroup V] [Module ℂ V]

namespace Ladder

variable (T : Ladder N C)

def action (i j : Column) (h : j.index < N) (F : (T.atCol j ⟶ T.atCol i) → V) : V :=
  ∑ e, i.weight j e • F (T.atEdge i j h e)

theorem noEdge {i j : Column} (h : j.index < N) (F : (T.atCol j ⟶ T.atCol i) → V)
    (he : j.level ≠ i.level+1) : T.action i j h F = 0 :=
  Finset.sum_eq_zero fun e _ => (he (Column.order i j e)).elim

theorem ba (i j : ℕ) (h : j < N) (F : (T.ambient.X j ⟶ T.marked.X i) → V) :
    T.action (.b i) (.a j) h F = 0 := Finset.sum_eq_zero fun e _ => e.elim0

theorem ab (i : ℕ) (h : i < N) (F : (T.marked.X i ⟶ T.ambient.X i) → V) :
    T.action (.a i) (.b i) h F = F (T.link i h) := by
  let e : Column.Edge (.a i) (.b i) ≃ Fin 1 := finCongr (by simp [Column.count])
  calc
    _ = ∑ _ : Fin 1, (1 : ℂ) • F (T.link i h) := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by simp

theorem aa (i : ℕ) (h : i+1 < N) (F : (T.ambient.X (i+1) ⟶ T.ambient.X i) → V) :
    T.action (.a i) (.a (i+1)) h F = ∑ t, sign t.val • F (T.ambient.face i h t) :=
  Fintype.sum_equiv (finCongr (by simp [Column.count])) _ _ fun _ => rfl

theorem bb (i : ℕ) (h : i+1 < N) (F : (T.marked.X (i+1) ⟶ T.marked.X i) → V) :
    T.action (.b i) (.b (i+1)) h F = -∑ t, sign t.val • F (T.marked.face i h t) := by
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (finCongr (by simp [Column.count])) _ _ fun e => ?_
  exact neg_smul _ _

end Ladder

omit [Module ℂ V] in
theorem sum_slot (F : ∀ i : Column, i.index < N → V) :
    ∑ i, F (slot N i) (slot_le N i) = ∑ i : Fin N, F (.a i.val) i.isLt + ∑ i : Fin N, F (.b i.val) i.isLt := by
  rw [Fin.sum_univ_add]
  have h (j) (c : Column) (e : slot N j = c) (hc : c.index < N) : F (slot N j) (slot_le N j) = F c hc := by
    subst c
    rfl
  exact congrArg₂ (·+·) (Finset.sum_congr rfl fun i _ => h _ _ (slot_a N i) _)
    (Finset.sum_congr rfl fun i _ => h _ _ (slot_b N i) _)

omit [Module ℂ V] in
theorem sum_place (F : ∀ i : ℕ, i < N → V) (t : ℕ) (hf : ∀ i h, i ≠ t → F i h = 0) :
    ∑ i : Fin N, F i.val i.isLt = if h : t < N then F t h else 0 := by
  split
  · rename_i h
    exact Finset.sum_eq_single (⟨t,h⟩ : Fin N) (fun b _ hb => hf _ _ (fun e => hb (Fin.ext e))) (by simp)
  exact Finset.sum_eq_zero fun b _ => hf _ _ (by omega)

end SharpPeriods.Hyperdescent.Pair
