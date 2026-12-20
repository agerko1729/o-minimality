module

public import PeriodGeometricStrata.Cycles

@[expose] public section

/-!
# Definability by comparison on a dense open of each integral subvariety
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

open SharpLN.LN AlgebraicBundle
variable {b v : ℕ} (U : Locus.Domain S b)

open SharpLN.Filtration Converse

variable (a : Values p i k b v) (R : GeometricPeriods.Selection)

def Represented (T : Piece S) : Prop :=
  ∃ (h : Supports p i T.support) (D : Image (family p i k T h)),
    R D ∧ D.Algebraic (restrict U T.enter) (reading p i k T.enter h a)

theorem contains (h : Generic (Represented p i k U a R) (Supports p i))
    {g : RealSpace b → Hodge.Vec v} (hg : Continued p i k U a g) :
    Def (strata R) (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ g)) := by
  obtain ⟨J,hJ⟩ := h.all (selectable p i)
  apply assemble U J
  intro T ht
  obtain ⟨s,D,hD,hA⟩ := (hJ T ht).1
  have e : Included (strata R) (strata R) := fun _ _ hf => hf
  exact e.atom ⟨rfl,rfl,Graph.stratum D hD hA (hg.branch T.enter s D)⟩

end SharpPeriods.GeometricStrata
