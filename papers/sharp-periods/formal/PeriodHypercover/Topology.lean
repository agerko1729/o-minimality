module

public import PeriodHypercover.Change
public import PeriodHypercover.Naturality

@[expose] public section

/-!
# Complex points and finite type after base change
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Change

variable {N m n : ℕ} {S T : Space} (D : Truncated N) (p : D.X 0 ⟶ S) (u : T ⟶ S)


theorem bounded (h : D.Bounded) [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType T.hom] [CompactSpace T.left] : (diagram D p u).Bounded := by
  let F (n : ℕ) (hn : n ≤ N) := fiber (X := h.space hn) (Y := FiniteSpace.mk T)
    (Z := FiniteSpace.mk S) (D.toBase p hn) u
  constructor
  · intro j hj
    change LocallyOfFiniteType (Y D p u j).hom
    rw [Y,dite_eq_left hj]
    exact (F j hj).finite
  · intro j hj
    change CompactSpace (Y D p u j).left
    rw [Y,dite_eq_left hj]
    exact (F j hj).compact

def combine (h : n ≤ N) (z : Schemes.matching (D.toBase p h) u) : Point (Y D p u n) :=
  lift D p u h z.val.1 z.val.2 z.property

theorem continuous_combine (h : n ≤ N) : Continuous (combine D p u h) :=
  (continuous_along (iso D p u h).inv).comp (pullHomeo (D.toBase p h) u).symm.continuous

variable {k : ℕ} {hk : k ≤ N} (x : (diagram D p u).Match hk n)

def parameter : Point T :=
  (diagram D p u).entry x.val (Nat.zero_le k) (zero n) ≫ second D p u (Nat.zero_le N)

theorem continuous_parameter : Continuous (parameter D p u (hk := hk) (n := n)) :=
  (continuous_along _).comp (Truncated.continuous_entry (Nat.zero_le k) (zero n))

theorem same {j} (hj : j ≤ k) (g : Arrow j n) :
    (diagram D p u).entry x.val hj g ≫ second D p u (hj.trans hk) = parameter D p u x := by
  let z := Nat.zero_le k
  have eq := x.property z hj (zero j) g
  rw [Subsingleton.elim (g.comp (zero j)) (zero n)] at eq
  rw [parameter,eq,along,Category.assoc]
  exact (congrArg (_ ≫ ·) (arrow_second D p u _ _ (zero j))).symm

end Change

end SharpPeriods.Hypercover
