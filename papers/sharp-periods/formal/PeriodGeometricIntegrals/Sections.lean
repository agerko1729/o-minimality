module

public import PeriodGeometricIntegrals.Value
public import PeriodAlgebraicBundleRestriction
public import PeriodGeometricAffine

@[expose] public section

/-!
# Every algebraic section on the model comes from a relative de Rham class
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
variable (S : Emb K) (E : B.Presentation) (k : ℕ)

variable (T : AlgebraicBundleCut.Ready B k)

theorem classes : Bijective (GeometricDiagram.section_ T) := by
  let f := AlgebraicBundleCut.combo (AlgebraicBundleBase.restricted B k) T.v
  have l : LeftInverse f (GeometricDiagram.section_ T) := GeometricDiagram.expanded T
  exact ⟨l.injective,fun b => ⟨f b,T.basis.1 (l _)⟩⟩

variable (r : ℕ)
open FreeConnection

theorem onto_sections : Surjective (section_ (A := K) (r := r)) := by
  intro t
  let b := localFrame (full K) r
  choose v h using fun i => fromRing_bijective.2 (b.repr t i)
  refine ⟨v,?_⟩
  change ∑ i, fromRing (full K) (v i) • b i = _
  simp only [h]
  exact b.sum_repr t

theorem sections : Surjective (FreeConnection.section_ ∘ GeometricDiagram.section_ T) :=
  (onto_sections T.r).comp (classes B k T).2

end SharpPeriods.GeometricIntegrals
