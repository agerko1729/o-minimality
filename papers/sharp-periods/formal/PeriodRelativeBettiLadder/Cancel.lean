module

public import PeriodRelativeBettiLadder.Sweep

@[expose] public section

/-!
# Cancellation of weighted composites in a relative diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory

variable {N : ℕ} {C : Type*} [Category.{0} C] {V : Type} [AddCommGroup V] [Module ℂ V]

def alt {n : ℕ} (u : Fin n → V) : V := ∑ i, sign i.val • u i

theorem alt_next {n} (u : Fin (n+1) → V) : alt u = u 0 - alt (fun j => u j.succ) := by
  unfold alt
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,sign_zero,sign_next,one_smul,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem alt_cancel (n : ℕ) (u : Fin n → Fin (n+1) → V)
    (h : ∀ i j, i ≤ j → u i j.succ = u j i.castSucc) : alt (fun i => alt (u i)) = 0 := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    let v := fun (i : Fin n) (j : Fin (n+1)) => u i.succ j.succ
    have he := ih v (fun i j e => h i.succ j.succ (by simpa using e))
    have hh : (fun i => alt (u i)) = (fun i => u 0 i.succ - alt (fun j => u i j.succ)) := by
      funext i
      rw [alt_next,h 0 i (Fin.zero_le _)]
      rfl
    rw [hh,show alt (fun i => u 0 i.succ - alt (fun j => u i j.succ)) =
      alt (fun i => u 0 i.succ) - alt (fun i => alt (fun j => u i j.succ)) by
        simp only [alt,smul_sub,Finset.sum_sub_distrib]]
    rw [alt_next (fun i => alt (fun j => u i j.succ)),sub_sub_cancel]
    exact he

theorem Level.cancel (T : Level N C) (i : ℕ) (h : i+2 < N) (F : (T.X (i+2) ⟶ T.X i) → V) :
    ∑ s, sign s.val • ∑ t, sign t.val • F (T.face (i+1) h t ≫ T.face i (by omega) s) = 0 :=
  alt_cancel (i+2) _ (fun a b k => congrArg F (T.law i h a b k))

namespace Ladder

variable (T : Ladder N C) (i j : Column) (hi : i.index < N) (hj : j.index < N)
  (F : (T.atCol j ⟶ T.atCol i) → V)

def twice := T.sweep i fun t _ e => T.action t j hj fun f => F (f ≫ e)

include hi in
theorem cancels : T.twice i j hj F = 0 := by
  by_cases he : j.level = i.level+2
  swap
  · unfold twice sweep action
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro e _
    have h := Column.order _ _ e
    dsimp only
    rw [Finset.sum_eq_zero (fun r _ => ?_),smul_zero]
    have hh := Column.order _ _ r
    omega
  cases i <;> cases j
  case a.a i j =>
    change j = i+2 at he
    subst j
    change i+2 < N at hj
    unfold twice
    rw [T.sweep_a i hi,dite_eq_left (by omega)]
    simp only [aa,ba,add_zero]
    exact T.ambient.cancel i hj F
  case a.b i j =>
    have e : j = i+1 := Nat.succ.inj he
    subst j
    change i+1 < N at hj
    unfold twice
    rw [T.sweep_a i hi,dite_eq_left hj]
    simp only [ab,bb,T.square,add_neg_cancel]
  case b.a i j =>
    change j < N at hj
    unfold twice
    rw [sweep_b]
    split
    · simp only [ba,smul_zero,Finset.sum_const_zero,neg_zero]
    rfl
  case b.b i j =>
    have e : j = i+2 := Nat.succ.inj he
    subst j
    change i+2 < N at hj
    unfold twice
    rw [sweep_b,dite_eq_left (by omega)]
    simp only [bb,smul_neg,Finset.sum_neg_distrib,neg_neg]
    exact T.marked.cancel i hj F

end Ladder

end SharpPeriods.Hyperdescent.Pair
