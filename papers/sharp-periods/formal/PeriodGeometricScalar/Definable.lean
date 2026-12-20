module

public import PeriodGeometricScalar.Patch

@[expose] public section

/-!
# Vector periods and semialgebraic incidences generate no extra definable sets
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

open Boxes
variable {S : Schemes.Space} {j : ℕ}

variable [Smooth S.hom] {P : Pair S} (D : Image P) {k v : ℕ} {L : Assignment} {R : Selection}
  {U : Locus.Domain S k} {a : Reading P k v} {f : RealSpace k → Hodge.Vec v}

theorem graph (hL : Reads R L) (hD : R D) (ha : D.Algebraic U a) (hb : Branch P U a f) :
    Def L (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) := by
  obtain ⟨I,hI,h⟩ := ha
  have e (T : Test S k) : Locus.domain (Locus.incidence T) = T.domain := by
    ext x
    constructor
    · rintro ⟨⟨y,p⟩,hp,rfl⟩
      exact ⟨p,hp⟩
    · rintro ⟨p,hp⟩
      exact ⟨(x,p),hp,rfl⟩
  have eq : Locus.domain U = ⋃ T ∈ I,T.domain := by
    simp only [hI,Locus.domain,image_iUnion,← e]
  rw [eq]
  apply graph_union
  intro T hT
  obtain ⟨s,hs⟩ := h T hT
  exact test D T s (hI.symm ▸ subset_iUnion₂_of_subset T hT Subset.rfl) hs hL hD hb

theorem general (h : Reads R L) : Included (strata R) L := by
  refine of_atoms fun _ _ _ _ t => ?_
  cases t.2.2 with
  | stratum D hD ha hb => exact graph D h hD ha hb

theorem converse (R : Selection) : Included (strata R) (language R) := general (reads R)

theorem same (R : Selection) (n : ℕ) (X : Set (RealSpace n)) :
    Def (language R) X ↔ Def (strata R) X :=
  ⟨inclusion R n X,converse R n X⟩

end SharpPeriods.GeometricScalar
