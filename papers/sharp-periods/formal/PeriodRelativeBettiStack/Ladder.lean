module

public import PeriodRelativeBettiStack.Shape

@[expose] public section

/-!
# Horizontal links and simplicial faces in the stack
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open CategoryTheory
open scoped Classical

structure Ladder (G : Diagram.Shape) (N : ℕ) (C : Type*) [Category.{0} C] where
  level : G.Node → Pair.Level N C
  link : ∀ i j, G.Edge i j → ∀ n, n < N → ((level j).X n ⟶ (level i).X n)
  square : ∀ i j (e : G.Edge i j) n (h : n+1 < N) (t : Fin (n+2)),
    (level j).face n h t ≫ link i j e n (by omega) = link i j e (n+1) h ≫ (level i).face n h t

namespace Ladder

variable {G : Diagram.Shape} {N : ℕ} {C : Type*} [Category.{0} C] (L : Ladder G N C)

abbrev atCol (c : Column G) := (L.level c.1).X c.2

def atEdge (c b : Column G) (h : b.2 < N) (e : Column.Edge G c b) : L.atCol b ⟶ L.atCol c := by
  rcases c with ⟨i,n⟩
  rcases b with ⟨j,m⟩
  by_cases he : m = n
  · subst m
    exact L.link i j ((Column.same G i j n).symm e) n h
  have hh := (Column.cases' G e).resolve_left he
  have hj : j = i := hh.1
  have hm : m = n+1 := hh.2
  subst j
  subst m
  exact (L.level i).face n h ((Column.next G i n).symm e)

@[simp] theorem atEdge_same (i j : G.Node) (n : ℕ) (h : n < N) (e : G.Edge i j) :
    L.atEdge (i,n) (j,n) h (Column.same G i j n e) = L.link i j e n h := by
  simp [atEdge]

@[simp] theorem atEdge_next (i : G.Node) (n : ℕ) (h : n+1 < N) (e : Fin (n+2)) :
    L.atEdge (i,n) (i,n+1) h (Column.next G i n e) = (L.level i).face n h e := by
  simp [atEdge]

abbrev term (i : (shape G N).Node) := L.atCol (slot G N i)

def arrow (i j : (shape G N).Node) (e : (shape G N).Edge i j) : L.term j ⟶ L.term i :=
  L.atEdge _ _ (slot_le G N j) e

/-- Formal cancellation of horizontal composites in each layer. -/
def Cancel := ∀ i j n (h : n < N), ∑ t, ∑ e : G.Edge i t, ∑ f : G.Edge t j,
  (G.weight i t e * G.weight t j f) • Cycles.Chains.atom (L.link t j f n h ≫ L.link i t e n h) = 0

end Ladder

end SharpPeriods.Hyperdescent.Stack
