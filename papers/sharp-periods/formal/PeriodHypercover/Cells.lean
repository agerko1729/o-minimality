module

public import PeriodHypercover.Attach

@[expose] public section

/-!
# Degeneracies of freely attached simplices
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Truncated.Boundary

variable {N k : ℕ} {D : Truncated N} {hk : k ≤ N} {A : Space}
  (F : D.Boundary hk (k+1) A)
variable {m n : ℕ}


abbrev EpiIndex (n k : ℕ) := {u : Arrow n (k+1) // Surjective u}

abbrev enlarge (D : Truncated N) (k : ℕ) (A : Space) (n : ℕ) :=
  Attach.sum (D.X n) A (EpiIndex n k)

abbrev previous (D : Truncated N) (k : ℕ) (A : Space) (n : ℕ) : D.X n ⟶ enlarge D k A n :=
  Attach.old (D.X n) A (EpiIndex n k)

abbrev enter (D : Truncated N) (k : ℕ) (A : Space) {n} (u : EpiIndex n k) : A ⟶ enlarge D k A n :=
  Attach.cell (D.X n) A _ u

def action (hn : n ≤ N) (u : Arrow n (k+1)) : A ⟶ enlarge D k A n :=
  if h : Surjective u then enter D k A ⟨u,h⟩ else F.missing hn u h ≫ previous D k A n

def arrow (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n) : enlarge D k A n ⟶ enlarge D k A m :=
  Attach.out (D.map hm hn f ≫ previous D k A m) (fun u => F.action hm (u.val.comp f))

theorem previous_arrow (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n) :
    previous D k A n ≫ F.arrow hm hn f = D.map hm hn f ≫ previous D k A m :=
  Attach.old_out ..

theorem enter_arrow (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n) (u : EpiIndex n k) :
    enter D k A u ≫ F.arrow hm hn f = F.action hm (u.val.comp f) :=
  Attach.cell_out ..

theorem action_onto (hn : n ≤ N) (u : EpiIndex n k) :
    F.action hn u.val = enter D k A u := dite_eq_left u.2

theorem action_small (hn : n ≤ k) (u : Arrow n (k+1)) :
    F.action (hn.trans hk) u = F.get hn u ≫ previous D k A n := by
  rw [action,dite_eq_right (small hn u),F.missing_get hn]

theorem action_arrow (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n) (u : Arrow n (k+1)) :
    F.action hn u ≫ F.arrow hm hn f = F.action hm (u.comp f) := by
  by_cases h : Surjective u
  · rw [action,dite_eq_left h,enter_arrow]
  · rw [action,dite_eq_right h,action,dite_eq_right (nononto h f),Category.assoc,
      previous_arrow,← Category.assoc,← F.missing_comp hn hm u h f]

end Truncated.Boundary

end SharpPeriods.Hypercover
