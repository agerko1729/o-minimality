module

public import PeriodHypercover.Initial
public import PeriodHypercover.Filling

@[expose] public section

/-!
# Simultaneous hypercovers of a morphism of finite-type complex schemes
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

open Truncated
variable {X Y : Space} (i : Y ⟶ X) (N : ℕ)


structure Pair (k : ℕ) where
  ambient : Stage X N k
  marked : Stage Y N k
  map : Hom marked.D ambient.D
  base : marked.base.hom ≫ map.app 0 (Nat.zero_le _) = i ≫ ambient.base.hom

namespace Pair

def start : Pair i N 0 where
  ambient := Initial.stage X N
  marked := Initial.stage Y N
  map := Initial.hom i
  base := (Category.id_comp i).trans (Category.comp_id i).symm

variable [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
  [CompactSpace X.left] [CompactSpace Y.left]

def next {k} (C : Pair i N k) (hk : k ≤ N) : Pair i N (k+1) := by
  let F := C.marked.bounded.fill hk
  let G := C.ambient.bounded.fill hk
  let H := G.add (F.edge.map C.map)
  have h : F.edge.Commutes H.edge C.map (Attach.cell G.A F.A Unit ()) := G.compatible C.map F
  refine { ambient := C.ambient.next H.edge H.lifts
           marked := C.marked.next F.edge F.lifts
           map := h.extend
           base := ?_ }
  let z := Nat.zero_le N
  change (C.marked.base.hom ≫ F.edge.incl.app 0 z) ≫ h.extend.app 0 z =
    i ≫ (C.ambient.base.hom ≫ H.edge.incl.app 0 z)
  rw [Category.assoc,h.lifts_map,← Category.assoc,C.base,Category.assoc]

theorem partial_cover (k : ℕ) (hk : k ≤ N) : Nonempty (Pair i N k) := by
  induction k with
  | zero => exact ⟨start i N⟩
  | succ k ih =>
    have h := (Nat.le_succ k).trans hk
    exact ⟨next i N (ih h).some h⟩

end Pair

/-- Every morphism admits compatible truncated hypercovers of arbitrary
order. Each positive term is affine and smooth over the ground field. -/
theorem pair [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [CompactSpace X.left] [CompactSpace Y.left] : Nonempty (Pair i N N) :=
  Pair.partial_cover i N N le_rfl

theorem closed [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left] :
    Nonempty (Pair i N N) := by
  have : LocallyOfFiniteType Y.hom := by rw [← i.w]; infer_instance
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace i.left
  exact pair i N

end SharpPeriods.Hypercover
