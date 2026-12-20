module

public import PeriodHypercover.Base

@[expose] public section

/-!
# Smooth affine hypercovers for complex algebraic pairs
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace


structure Claims : Prop where
  pair : ∀ {X Y : Space} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [CompactSpace X.left] [CompactSpace Y.left] (f : Y ⟶ X) (N : ℕ), Nonempty (Pair f N N)
  closed : ∀ {X Y : Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (f : Y ⟶ X) [IsClosedImmersion f.left] (N : ℕ), Nonempty (Pair f N N)
  covers : ∀ {X : Space} {N : ℕ} (C : Truncated.Stage X N N), C.D.Covers
  model : ∀ {N k : ℕ} (D : Truncated N) (h : k ≤ N) (n : ℕ), D.Bounded →
    ∃ B : D.Shell h n, ∃ t : Point B.base.obj ≃ₜ D.Match h n, ⇑t = B.face.realize
  change : ∀ {N : ℕ} {S T : Space} (D : Truncated N) (p : D.X 0 ⟶ S) (u : T ⟶ S),
    D.Covers → (Change.diagram D p u).Covers

theorem verified : Claims where
  pair := fun f N => pair f N
  closed := fun f _ N => closed f N
  covers := Truncated.Stage.covers
  model := fun _ h n t => ⟨t.shell h n,(t.shell h n).homeo,rfl⟩
  change := Change.covers

end SharpPeriods.Hypercover
