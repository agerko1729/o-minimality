module

public import PeriodRelativeBettiStack.Shape
public import PeriodRelativeBettiLadder.Action

@[expose] public section

/-!
# Summing over incoming and outgoing edges of a stacked diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open scoped Classical
variable {G : Diagram.Shape} {N : ℕ} {V : Type} [AddCommGroup V]

theorem sum_two (a : ∀ c : Column G, c.2 < N → V) (i : G.Node) (n m : ℕ) (hn : n < N) (hm : m ≠ n)
    (h : ∀ j k (hk : k < N), k ≠ n → (j ≠ i ∨ k ≠ m) → a (j,k) hk = 0) :
    (∑ b, a (slot G N b) (slot_le G N b)) = ∑ j, a (j,n) hn + if u : m < N then a (i,m) u else 0 := by
  let b (j) (k : ℕ) (hk : k < N) := if k = n then a (j,k) hk else 0
  let c (j) (k : ℕ) (hk : k < N) := if k = n then 0 else a (j,k) hk
  have he (j) (k : ℕ) (hk : k < N) : a (j,k) hk = b j k hk + c j k hk := by
    unfold b c
    split <;> simp
  have hb (j) : (∑ k : Fin N, b j k.val k.isLt) = a (j,n) hn := by
    rw [Pair.sum_place (b j) n (fun _ _ h' => ite_eq_right h'),dite_eq_left hn]
    exact ite_eq_left rfl
  have hc : (∑ j, ∑ k : Fin N, c j k.val k.isLt) = if u : m < N then a (i,m) u else 0 := by
    rw [Finset.sum_eq_single i]
    · rw [Pair.sum_place (c i) m (by
        intro k hk hkm
        unfold c
        split
        · rfl
        exact h _ _ _ (by assumption) (.inr hkm))]
      simp only [c,ite_eq_right hm]
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold c
      split
      · rfl
      exact h _ _ _ (by assumption) (.inl hj)
    simp
  rw [sum_slot]
  conv_lhs =>
    enter [2,j,2,k]
    rw [he]
  simp only [Finset.sum_add_distrib,hb,hc]

variable (i : G.Node) (n : ℕ) (hn : n < N)

theorem outgoing (a : ∀ c : Column G, c.2 < N → Column.Edge G (i,n) c → V) :
    (∑ b, ∑ e, a (slot G N b) (slot_le G N b) e) =
      (∑ j, ∑ e, a (j,n) hn (Column.same G i j n e)) +
        if h : n+1 < N then ∑ e, a (i,n+1) h (Column.next G i n e) else 0 := by
  let T := fun c h => ∑ e, a c h e
  have h (j) (k : ℕ) (hk : k < N) (h₁ : k ≠ n) (h₂ : j ≠ i ∨ k ≠ n+1) : T (j,k) hk = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have he := (Column.cases' G e).resolve_left h₁
    exact (h₂.elim (fun u => u he.1) (fun u => u he.2)).elim
  refine (sum_two T i n (n+1) hn (by omega) h).trans (congrArg₂ (·+·) ?_ ?_)
  · exact Finset.sum_congr rfl fun j _ => ((Column.same G i j n).sum_comp _).symm
  split
  · exact ((Column.next G i n).sum_comp _).symm
  rfl

theorem incoming_zero (h : 0 < N) (a : ∀ c : Column G, c.2 < N → Column.Edge G c (i,0) → V) :
    (∑ b, ∑ e, a (slot G N b) (slot_le G N b) e) =
      ∑ j, ∑ e, a (j,0) h (Column.same G j i 0 e) := by
  let T := fun c h' => ∑ e, a c h' e
  refine (sum_slot G N T).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Pair.sum_place (fun k hk => T (j,k) hk) 0 (by
    intro k hk he
    refine Finset.sum_eq_zero fun e _ => ?_
    have h' := (Column.cases' G e).resolve_left (Ne.symm he)
    exact (Nat.succ_ne_zero k h'.2.symm).elim),dite_eq_left h]
  exact ((Column.same G j i 0).sum_comp _).symm

theorem incoming_next (h : n+1 < N) (a : ∀ c : Column G, c.2 < N → Column.Edge G c (i,n+1) → V) :
    (∑ b, ∑ e, a (slot G N b) (slot_le G N b) e) =
      (∑ j, ∑ e, a (j,n+1) h (Column.same G j i (n+1) e)) +
        ∑ e, a (i,n) (by exact Nat.lt_trans (Nat.lt_succ_self n) h) (Column.next G i n e) := by
  let T := fun c h' => ∑ e, a c h' e
  have ht (j) (k : ℕ) (hk : k < N) (h₁ : k ≠ n+1) (h₂ : j ≠ i ∨ k ≠ n) : T (j,k) hk = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have he := (Column.cases' G e).resolve_left (Ne.symm h₁)
    exact (h₂.elim (fun u => u he.1.symm) (fun u => u (Nat.succ.inj he.2.symm))).elim
  have e := sum_two T i (n+1) n h (by omega) ht
  rw [dite_eq_left (Nat.lt_of_succ_lt h)] at e
  exact e.trans (congrArg₂ (·+·)
    (Finset.sum_congr rfl (fun j _ => ((Column.same G j i (n+1)).sum_comp _).symm))
    ((Column.next G i n).sum_comp _).symm)

end SharpPeriods.Hyperdescent.Stack
