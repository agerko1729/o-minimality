module

public import PeriodRelativeBettiLadder.Shape
public import PeriodRelativeBettiHyper.Ordinal

@[expose] public section

/-!
# Pairs of truncated simplicial diagrams in a category
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory

variable {N : ℕ} {C : Type*} [Category.{0} C]

structure Level (N : ℕ) (C : Type*) [Category.{0} C] where
  X : ℕ → C
  face : ∀ i, i+1 < N → Fin (i+2) → (X (i+1) ⟶ X i)
  law : ∀ i (h : i+2 < N) (a b : Fin (i+2)), a ≤ b →
    face (i+1) h b.succ ≫ face i (by omega) a = face (i+1) h a.castSucc ≫ face i (by omega) b

structure Ladder (N : ℕ) (C : Type*) [Category.{0} C] where
  ambient : Level N C
  marked : Level N C
  link : ∀ i, i < N → (marked.X i ⟶ ambient.X i)
  square : ∀ i (h : i+1 < N) (a : Fin (i+2)),
    marked.face i h a ≫ link i (by omega) = link (i+1) h ≫ ambient.face i h a

namespace Ladder

variable (T : Ladder N C)

abbrev atCol : Column → C
  | .a i => T.ambient.X i
  | .b i => T.marked.X i

def atEdge : ∀ i j, j.index < N → Column.Edge i j → (T.atCol j ⟶ T.atCol i)
  | .a i,.a j,h,e => by
    have hj : j = i+1 := Column.order _ _ e
    subst j
    exact T.ambient.face i h (Fin.cast (by simp [Column.count]) e)
  | .b i,.b j,h,e => by
    have hj : j = i+1 := Nat.succ.inj (Column.order _ _ e)
    subst j
    exact T.marked.face i h (Fin.cast (by simp [Column.count]) e)
  | .a i,.b j,h,e => by
    have hj : j = i := Nat.succ.inj (Column.order _ _ e)
    subst j
    exact T.link i h
  | .b _,.a _,_,e => e.elim0

abbrev term (i : (shape N).Node) := T.atCol (slot N i)

def arrow (i j : (shape N).Node) (e : (shape N).Edge i j) : T.term j ⟶ T.term i :=
  T.atEdge _ _ (slot_le N j) e

end Ladder

open Hypercover Schemes

def level (D : Truncated N) : Level N Space where
  X i := D.X (i+1)
  face i h e := D.map (by omega) (by omega) (skip e)
  law _ _ _ _ h := by rw [← D.comp',← D.comp',skip_skip _ _ h]

def ladder {D E : Truncated N} (f : Hom E D) : Ladder N Space where
  ambient := level D
  marked := level E
  link i h := f.app (i+1) h
  square _ _ a := f.natural _ _ (skip a)

end SharpPeriods.Hyperdescent.Pair
