module

public import PeriodHypercover.Topology

@[expose] public section

/-!
# Base change of maps of augmented diagrams
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace


namespace Change

variable {N : ℕ} {D E : Truncated N} {S T : Space} (a : Hom D E)
  {p : D.X 0 ⟶ S} {q : E.X 0 ⟶ S} (u : T ⟶ S)
  (e : a.app 0 (Nat.zero_le _) ≫ q = p) {n : ℕ}

include e in
theorem commutes (hn : n ≤ N) : a.app n hn ≫ E.toBase q hn = D.toBase p hn := by
  rw [Truncated.toBase,← Category.assoc,← a.aug,Category.assoc,e]
  rfl

def component (hn : n ≤ N) : Y D p u n ⟶ Y E q u n :=
  lift E q u hn (first D p u hn ≫ a.app n hn) (second D p u hn)
    (by rw [Category.assoc,commutes a e,eq'])

@[simp] theorem component_first (hn : n ≤ N) :
    component a u e hn ≫ first E q u hn = first D p u hn ≫ a.app n hn := lift_first ..

@[simp] theorem component_second (hn : n ≤ N) :
    component a u e hn ≫ second E q u hn = second D p u hn := lift_second ..

def map : Hom (diagram D p u) (diagram E q u) where
  app _ h := component a u e h
  natural hm hn f := by
    change arrow D p u hm hn f ≫ component a u e hm = component a u e hn ≫ arrow E q u hm hn f
    apply ext E q u hm
    · rw [Category.assoc,Category.assoc,component_first,arrow_first,← Category.assoc,
        arrow_first,← Category.assoc (component a u e hn),component_first,Category.assoc,
        Category.assoc,a.natural]
    · simp

end Change

end SharpPeriods.Hypercover
