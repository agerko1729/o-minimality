module

public import PeriodDiagramCover.Family
public import PeriodAlgebraicBundleDiagram

@[expose] public section

/-!
# All composites in a finite graded diagram form a finite family
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramCover

open Schemes
open scoped Schemes
variable {G : Diagram.Shape}

structure Network (G : Diagram.Shape) where
  X : G.Node → Space
  [finite : ∀ i, LocallyOfFiniteType (X i).hom]
  [compact : ∀ i, CompactSpace (X i).left]
  step : ∀ i j, G.Edge i j → (X j ⟶ X i)
attribute [instance] Network.finite Network.compact

namespace Network
variable (F : Network G)
inductive Reach : ∀ {i j}, (F.X i ⟶ F.X j) → Prop
  | unit (i) : Reach (𝟙 (F.X i))
  | cons {i j t} (e : G.Edge t i) (p : F.X t ⟶ F.X j) (h : Reach p) : Reach (F.step t i e ≫ p)

variable {i j t : G.Node}
theorem single (e : G.Edge t i) : F.Reach (F.step t i e) := by
  simpa only [Category.comp_id] using Reach.cons (F := F) e _ (Reach.unit t)

theorem append {p : F.X i ⟶ F.X j} (hp : F.Reach p) {q : F.X j ⟶ F.X t} (hq : F.Reach q) :
    F.Reach (p ≫ q) := by
  induction hp with
  | unit => rwa [Category.id_comp]
  | cons e p _ ih => rw [Category.assoc]; exact .cons e _ (ih hq)

def routes (i j : G.Node) : Set (F.X i ⟶ F.X j) := {p | F.Reach p}

theorem bound (i j : G.Node) : (F.routes i j).Finite := by
  suffices h : ∀ n i, G.level i < n → (F.routes i j).Finite from h _ _ (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro i hi; exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    intro i hi
    let M := ⋃ t, ⋃ e : G.Edge t i, (fun p => F.step t i e ≫ p) '' F.routes t j
    have hm : M.Finite := by
      refine finite_iUnion fun t => finite_iUnion fun e => (ih t ?_).image _
      have := G.order _ _ e
      omega
    refine ((Set.finite_range (fun e : PLift (i = j) => eqToHom (congrArg F.X e.down))).union hm).subset ?_
    intro p hp
    cases hp with
    | unit => exact .inl ⟨⟨rfl⟩,rfl⟩
    | cons e p h => exact .inr (mem_iUnion₂.mpr ⟨_,e,_,h,rfl⟩)

abbrev family : Family G.Node where
  X := F.X
  reach := F.routes
  bound := F.bound
  self := Reach.unit
  comp h k := F.append h k
end Network

end SharpPeriods.DiagramCover
