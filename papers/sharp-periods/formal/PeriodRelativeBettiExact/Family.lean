module

public import PeriodRelativeBettiExact.Sequence
public import PeriodRelativeBettiLocal.Stratify
public import PeriodGeometricPeriods.Image

@[expose] public section

/-!
# The three scheme families of a relative pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Schemes

variable {S X Y : Schemes.Space}

def empty : Schemes.Space := Over.mk (Scheme.emptyTo Schemes.Ground)

def noPart (X : Schemes.Space) : empty ⟶ X :=
  Over.homMk (Scheme.emptyTo X.left) (Subsingleton.elim (α := (∅ : Scheme) ⟶ Schemes.Ground) _ _)

instance : IsEmpty empty.left := inferInstanceAs (IsEmpty (∅ : Scheme))
instance (X : Schemes.Space) : IsClosedImmersion (noPart X).left := by
  change IsClosedImmersion (Scheme.emptyTo X.left)
  infer_instance

structure Node (S : Schemes.Space) where
  X : Schemes.Space
  Y : Schemes.Space
  [finite : LocallyOfFiniteType X.hom]
  [compact : CompactSpace X.left]
  p : X ⟶ S
  i : Y ⟶ X
  [closed : IsClosedImmersion i.left]

attribute [instance] Node.finite Node.compact Node.closed

structure Triple (S : Schemes.Space) extends Node S where
  E : Schemes.Space
  F : Schemes.Space
  [emptyE : IsEmpty E.left]
  [emptyF : IsEmpty F.left]
  a : E ⟶ X
  b : F ⟶ Y
  [closedA : IsClosedImmersion a.left]
  [closedB : IsClosedImmersion b.left]

attribute [instance] Triple.emptyE Triple.emptyF Triple.closedA Triple.closedB

def triple [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X)
    [IsClosedImmersion i.left] : Triple S :=
  ⟨⟨X,Y,p,i⟩,empty,empty,noPart X,noPart Y⟩

abbrev Node.space [LocallyOfFiniteType S.hom] (A : Node S) := family A.p A.i

namespace Triple
variable (A : Triple S)

instance : LocallyOfFiniteType A.Y.hom := A.i.w ▸ inferInstanceAs (LocallyOfFiniteType (A.i.left ≫ A.X.hom))
instance : CompactSpace A.Y.left := QuasiCompact.compactSpace_of_compactSpace A.i.left

def node : Tag → Node S
  | .rel => A.toNode
  | .whole => ⟨A.X,A.E,A.p,A.a⟩
  | .part => ⟨A.Y,A.F,A.i ≫ A.p,A.b⟩

variable [LocallyOfFiniteType S.hom]

abbrev space (i : Tag) := (A.node i).space

def Stable := ∀ i, Local.Stable (A.space i)

end Triple

end SharpPeriods.RelativeBetti.LongExact
