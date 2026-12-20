module

public import PeriodRelativeBettiStack.Edges
public import PeriodRelativeBettiStack.Ladder
public import PeriodRelativeBettiLadder.Cancel

@[expose] public section

/-!
# Weighted composites between layers of the stack
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open CategoryTheory
namespace Ladder

variable {G : Diagram.Shape} {N : ℕ} {C : Type*} [Category.{0} C] (L : Ladder G N C)
  {V : Type} [AddCommGroup V] [Module ℂ V]

def act (a b : Column G) (h : b.2 < N) (F : (L.atCol b ⟶ L.atCol a) → V) :=
  ∑ e, Column.weight G a b e • F (L.atEdge a b h e)

theorem abstain (a b : Column G) (h : b.2 < N) (F : (L.atCol b ⟶ L.atCol a) → V)
    (h₁ : b.2 ≠ a.2) (h₂ : b.1 ≠ a.1 ∨ b.2 ≠ a.2+1) : L.act a b h F = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  have u := (Column.cases' G e).resolve_left h₁
  exact (h₂.elim (fun k => k u.1) (fun k => k u.2)).elim

theorem same (i j : G.Node) (n) (hn : n < N) (F : (L.atCol (j,n) ⟶ L.atCol (i,n)) → V) :
    L.act (i,n) (j,n) hn F = ∑ e : G.Edge i j, G.weight i j e • F (L.link i j e n hn) := by
  unfold act
  rw [← (Column.same G i j n).sum_comp]
  simp only [Column.weight_same,atEdge_same]

theorem next (i : G.Node) (n) (hn : n+1 < N) (F : (L.atCol (i,n+1) ⟶ L.atCol (i,n)) → V) :
    L.act (i,n) (i,n+1) hn F = ∑ t : Fin (n+2), (G.sign i * sign t.val) • F ((L.level i).face n hn t) := by
  unfold act
  rw [← (Column.next G i n).sum_comp]
  simp only [Column.weight_next,atEdge_next]

def twice (a b : Column G) (h : b.2 < N) (F : (L.atCol b ⟶ L.atCol a) → V) :=
  ∑ t, L.act a (slot G N t) (slot_le G N t) (fun e => L.act (slot G N t) b h (fun u => F (u ≫ e)))

variable (i : G.Node) (n : ℕ) (b : Column G) (hn : n < N) (hb : b.2 < N)
  (F : (L.atCol b ⟶ L.atCol (i,n)) → V)

theorem expand : L.twice (i,n) b hb F =
    (∑ j, ∑ e : G.Edge i j, G.weight i j e • L.act (j,n) b hb (fun u => F (u ≫ L.link i j e n hn))) +
      if h : n+1 < N then ∑ t : Fin (n+2),
        (G.sign i * sign t.val) • L.act (i,n+1) b hb (fun u => F (u ≫ (L.level i).face n h t)) else 0 := by
  let a := fun c h e => Column.weight G (i,n) c e • L.act c b hb (fun u => F (u ≫ L.atEdge (i,n) c h e))
  refine (outgoing i n hn a).trans ?_
  simp only [a,Column.weight_same,Column.weight_next,atEdge_same,atEdge_next]

theorem diagonal (H : L.Cancel) (j : G.Node) (A : (L.atCol (j,n) ⟶ L.atCol (i,n)) → V) :
    L.twice (i,n) (j,n) hn A = 0 := by
  rw [L.expand _ _ _ hn]
  have he (h : n+1 < N) (t : Fin (n+2)) :
      L.act (i,n+1) (j,n) hn (fun u => A (u ≫ (L.level i).face n h t)) = 0 :=
    L.abstain _ _ _ _ (by dsimp; omega) (.inr (by dsimp; omega))
  simp only [he,smul_zero,Finset.sum_const_zero,dite_eq_ite,ite_self,add_zero,same,Finset.smul_sum,smul_smul]
  simpa only [map_sum,map_smul,Cycles.Chains.extend_atom,map_zero] using congrArg (Cycles.Chains.extend A) (H i j n hn)

end Ladder

end SharpPeriods.Hyperdescent.Stack
