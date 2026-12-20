module

public import PeriodHypercover.Simplicial

@[expose] public section

/-!
# Maps between simplicial attachments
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

variable {E : Truncated N} {B : Space} (G : E.Boundary hk (k+1) B)
  (a : Hom D E) (b : A ⟶ B)


def Commutes : Prop :=
  ∀ {i} (hi : i ≤ k) (f : Arrow i (k+1)),
    F.get hi f ≫ a.app i (hi.trans hk) = b ≫ G.get hi f

def step (hn : n ≤ N) : enlarge D k A n ⟶ enlarge E k B n :=
  Attach.out (a.app n hn ≫ previous E k B n) (fun u => b ≫ enter E k B u)

theorem old_step (hn : n ≤ N) :
    previous D k A n ≫ step (k := k) a b hn = a.app n hn ≫ previous E k B n :=
  Attach.old_out ..

theorem new_step (hn : n ≤ N) (u : EpiIndex n k) :
    enter D k A u ≫ step (k := k) a b hn = b ≫ enter E k B u :=
  Attach.cell_out ..

variable {F G a b} (h : F.Commutes G a b)

include h

theorem Commutes.missing (hn : n ≤ N) (f : Arrow n (k+1)) (hf : ¬Surjective f) :
    F.missing hn f hf ≫ a.app n hn = b ≫ G.missing hn f hf := by
  let L := Factor.make f
  have e := Nat.le_of_lt_succ (L.lt hf)
  change (F.get e L.b ≫ D.map hn (e.trans hk) L.a) ≫ a.app n hn =
    b ≫ (G.get e L.b ≫ E.map hn (e.trans hk) L.a)
  rw [Category.assoc,a.natural,← Category.assoc,h e,Category.assoc]

theorem Commutes.action (hn : n ≤ N) (f : Arrow n (k+1)) :
    F.action hn f ≫ step (k := k) a b hn = b ≫ G.action hn f := by
  by_cases e : Surjective f
  · simp only [Boundary.action,dite_eq_left e,new_step]
  · simp only [Boundary.action,dite_eq_right e]
    rw [Category.assoc,old_step,← Category.assoc,h.missing hn f e,Category.assoc]

def Commutes.extend : Hom F.next G.next where
  app _ hn := step (k := k) a b hn
  natural hm hn f := by
    change F.arrow hm hn f ≫ step a b hm = step a b hn ≫ G.arrow hm hn f
    apply Attach.ext
    · rw [← Category.assoc,previous_arrow,Category.assoc,old_step,
        ← Category.assoc (previous D k A _),old_step,Category.assoc,previous_arrow,
        ← Category.assoc,← Category.assoc,a.natural]
    · intro u
      rw [← Category.assoc,enter_arrow,h.action,← Category.assoc (enter D k A _),
        new_step,Category.assoc,enter_arrow]

theorem Commutes.lifts_map (hn : n ≤ N) :
    F.incl.app n hn ≫ h.extend.app n hn = a.app n hn ≫ G.incl.app n hn :=
  old_step a b hn

end Truncated.Boundary

end SharpPeriods.Hypercover
