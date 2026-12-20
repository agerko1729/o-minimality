module

public import PeriodHypercover.Reindex
public import PeriodHypercover.Equations

@[expose] public section

/-!
# Representing compatible faces of a truncated diagram
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace


variable {N : ℕ} (D : Truncated N)

namespace Truncated

structure Bounded : Prop where
  finite : ∀ j, j ≤ N → LocallyOfFiniteType (D.X j).hom
  compact : ∀ j, j ≤ N → CompactSpace (D.X j).left

def Bounded.space {D : Truncated N} (h : D.Bounded) {j : ℕ} (hj : j ≤ N) : FiniteSpace :=
  @FiniteSpace.mk _ (h.finite j hj) (h.compact j hj)

variable {k : ℕ} (hk : k ≤ N) (n : ℕ)

/-- Algebraic cone to the diagram of faces. -/
structure Boundary (A : Space) where
  get : ∀ {j}, j ≤ k → Arrow j n → (A ⟶ D.X j)
  agree : ∀ {i j} (hi : i ≤ k) (hj : j ≤ k) (f : Arrow i j) (g : Arrow j n),
    get hi (g.comp f) = get hj g ≫ D.map (hi.trans hk) (hj.trans hk) f

structure Shell where
  base : FiniteSpace
  face : D.Boundary hk n base.obj
  lift : ∀ {A}, D.Boundary hk n A → (A ⟶ base.obj)
  read : ∀ {A} (x : D.Boundary hk n A) {j} (hj : j ≤ k) (f : Arrow j n),
    lift x ≫ face.get hj f = x.get hj f
  ext' : ∀ {A} (x y : A ⟶ base.obj),
    (∀ {j} (hj : j ≤ k) (f : Arrow j n), x ≫ face.get hj f = y ≫ face.get hj f) → x = y
  cont : ∀ {W : Type} [TopologicalSpace W] (z : W → Point base.obj),
    (∀ {j} (hj : j ≤ k) (f : Arrow j n), Continuous (along (face.get hj f) ∘ z)) → Continuous z

end Truncated

instance (m n : ℕ) : Finite (Arrow m n) :=
  Finite.of_injective (fun f : Arrow m n => (f : Fin m → Fin n)) DFunLike.coe_injective

abbrev Slot (k n : ℕ) := Σ j : Fin (k+1), Arrow j.val n
abbrev Relation (k n : ℕ) := Σ s : Slot k n, Slot k s.1.val

def slot {k n j : ℕ} (hj : j ≤ k) (f : Arrow j n) : Slot k n :=
  ⟨⟨j,Nat.lt_succ_of_le hj⟩,f⟩

theorem Slot.bound {k n : ℕ} (s : Slot k n) : s.1.val ≤ k :=
  Nat.le_of_lt_succ s.1.isLt

def Relation.child {k n : ℕ} (r : Relation k n) : Slot k n :=
  slot r.2.bound (r.1.2.comp r.2.2)

end SharpPeriods.Hypercover
