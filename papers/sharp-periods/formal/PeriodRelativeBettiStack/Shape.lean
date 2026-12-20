module

public import PeriodRelativeBettiLadder.Ladder

@[expose] public section

/-!
# The finite stack of a simplicial resolution over a weighted diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open CategoryTheory
open scoped Classical

abbrev Column (G : Diagram.Shape) := G.Node × ℕ

variable (G : Diagram.Shape)
namespace Column

def level (c : Column G) := G.level c.1 + c.2

def count (c b : Column G) :=
  if b.2 = c.2 then G.edges c.1 b.1 else if b.1 = c.1 ∧ b.2 = c.2+1 then c.2+2 else 0

abbrev Edge (c b : Column G) := Fin (count G c b)

def same (i j : G.Node) (n : ℕ) : G.Edge i j ≃ Edge G (i,n) (j,n) := finCongr (by simp [count])

def next (i : G.Node) (n : ℕ) : Fin (n+2) ≃ Edge G (i,n) (i,n+1) := finCongr (by simp [count])

theorem cases' {c b : Column G} (e : Edge G c b) :
    b.2 = c.2 ∨ (b.1 = c.1 ∧ b.2 = c.2+1) := by
  by_contra! h
  have h' := e.isLt
  have hn : ¬ (b.1 = c.1 ∧ b.2 = c.2+1) := fun t => h.2 t.1 t.2
  simp only [count,ite_eq_right h.1,ite_eq_right hn,Nat.not_lt_zero] at h'

def weight (c b : Column G) (e : Edge G c b) : ℂ :=
  if h : b.2 = c.2 then G.weight c.1 b.1 (Fin.cast (by simp [count,h]) e)
  else G.sign c.1 * sign e.val

@[simp] theorem weight_same (i j : G.Node) (n : ℕ) (e : G.Edge i j) :
    weight G (i,n) (j,n) (same G i j n e) = G.weight i j e := by
  simp [weight,same]

@[simp] theorem weight_next (i : G.Node) (n : ℕ) (e : Fin (n+2)) :
    weight G (i,n) (i,n+1) (next G i n e) = G.sign i * sign e.val := by
  simp [weight,next]

theorem order (c b : Column G) (e : Edge G c b) : level G b = level G c + 1 := by
  unfold level
  rcases cases' G e with h | ⟨h,h'⟩
  · have he := G.order c.1 b.1 (Fin.cast (by simp [count,h]) e)
    omega
  rw [h,h',Nat.add_assoc]

end Column

variable (N : ℕ)

def slot (x : Fin (G.count * N)) : Column G :=
  ((finProdFinEquiv.symm x).1,(finProdFinEquiv.symm x).2.val)

theorem slot_le (x : Fin (G.count * N)) : (slot G N x).2 < N :=
  (finProdFinEquiv.symm x).2.isLt

abbrev shape : Diagram.Shape where
  count := G.count * N
  level i := Column.level G (slot G N i)
  edges i j := Column.count G (slot G N i) (slot G N j)
  weight i j := Column.weight G (slot G N i) (slot G N j)
  order i j := Column.order G (slot G N i) (slot G N j)

def node (c : Column G) (h : c.2 < N) : (shape G N).Node := finProdFinEquiv (c.1,⟨c.2,h⟩)

@[simp] theorem slot_node (c : Column G) (h) : slot G N (node G N c h) = c := by
  simp [slot,node]

@[simp] theorem node_slot (x : (shape G N).Node) : node G N (slot G N x) (slot_le G N x) = x :=
  finProdFinEquiv.apply_symm_apply x

theorem sum_slot {V : Type*} [AddCommMonoid V] (a : ∀ c : Column G, c.2 < N → V) :
    (∑ x, a (slot G N x) (slot_le G N x)) = ∑ i : G.Node, ∑ n : Fin N, a (i,n.val) n.isLt := by
  let g := fun p : G.Node × Fin N => a (p.1,p.2.val) p.2.isLt
  exact (finProdFinEquiv.symm.sum_comp g).trans (Fintype.sum_prod_type g)

end SharpPeriods.Hyperdescent.Stack
