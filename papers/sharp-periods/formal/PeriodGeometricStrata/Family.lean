module

public import PeriodGeometricStrata.Shrink
public import PeriodGeometricPeriods.Model
public import PeriodGeometricPeriods.Language
public import PeriodHypercover.Spaces

@[expose] public section

/-!
# The relative derived image on each restricted family
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open SharpPeriods.RelativeBetti.Geometric

variable {S : Schemes.Space}
open GeometricPeriods

variable {X Y V : Schemes.Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left] (k : ℕ)

def change [Smooth V.hom] [CompactSpace V.left] (u : V ⟶ S)
    (h : Supports p i (range u.left)) : Pair V :=
  let B := Hypercover.FiniteSpace.fiber (X := ⟨X⟩) (Y := ⟨V⟩) (Z := ⟨S⟩) p u
  { X := Schemes.pull p u
    Y := Schemes.pull (i ≫ p) u
    finite := B.finite
    compact := B.compact
    p := Schemes.pr₂ p u
    i := Schemes.pullMap p u i
    degree := k
    stable := (RelativeBetti.Local.invariant _ _ (h.restricted _ _ u Subset.rfl)).stable }

abbrev family (T : Piece S) (h : Supports p i T.support) : Pair T.space :=
  change p i k T.enter h

/-- The underlying pair is obtained by base change before taking
its derived image. No properness is assumed. -/
def Realized (R : GeometricPeriods.Selection) (T : Piece S) : Prop :=
  ∃ (h : Supports p i T.support) (D : Image (family p i k T h)), R D

def Stratified (R : GeometricPeriods.Selection) : Prop :=
  ∃ D : Partition S univ, ∀ T ∈ D.pieces, Realized p i k R T

theorem stratified (R : GeometricPeriods.Selection)
    (h : Generic (Realized p i k R) (Supports p i)) : Stratified p i k R := by
  obtain ⟨D,hD⟩ := h.all (selectable p i)
  exact ⟨D,fun T ht => (hD T ht).1⟩

end SharpPeriods.GeometricStrata
