# Mixed comparison and boundary results

[The assembly](../PeriodSaitoResults.lean) states the closed proposition for
each group below. The [formalization guide](../../../../docs/SharpPeriods.md)
describes the scope and the remaining general comparison problem.

- [Mixed structures](MixedStructures.lean) and [comparison maps](ComparisonMaps.lean)
- [Curve geometry](CurveGeometry.lean), [projective geometry](ProjectiveGeometry.lean) and [pure Hodge structures](PureHodge.lean)
- [Open curves](OpenCurves.lean), [marked geometry](MarkedGeometry.lean) and [curve variations](CurveVariations.lean)
- [Tests on discs](DiscTests.lean), [limits](Limits.lean) and [algebraic families](AlgebraicBoundary.lean)
- [Mixed comparison, including the degree-one existence criterion for arbitrary pairs](MixedComparison.lean)

`SharpPeriods.SaitoResults.verified` assembles the theorems listed in these
files. Conclusions about arbitrary pairs in arbitrary degree are
conditional on the comparison data specified by each theorem.

## Extracting the curve theorems in Lean

The first statement concerns a single pair. `Small X` says that
the Krull dimension is at most one. `CompactSpace X.left`
refers to compactness in the Zariski topology, so it imposes
no compactness assumption on the complex points.

The second expands the conclusion for an isotrivial ambient
family. The chosen partition works for every degree. On each
piece, `Geometric` identifies the flags with those on the
original fibers. `BoundaryMixed.Both` is a conclusion for
every regular realization. Neither the flags nor admissibility
enter as hypotheses.

```lean
import PeriodDeligneGeometricCurves

open SharpPeriods AlgebraicGeometry CategoryTheory
open scoped SharpPeriods.Schemes

example (X Y : Schemes.Space) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] [IsSeparated X.hom]
    (s : DeligneCurveDimension.Small X) (i : Y ⟶ X) [IsClosedImmersion i.left] :
    ∀ k : ℕ, ∃! Z, DeligneCurves.Canonical s i k Z :=
  DeligneCurves.verified.intrinsic X Y s i

open DeligneGeometricCurves GeometricStrata RelativeBetti.Geometric

example {S X Y : Schemes.Space}
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left] [IsSeparated p.left]
    (h : DeligneIsotrivialPairs.Isotrivial p) :
    ∃ (_ : DeligneCurveLocalization.SmallFibers p) (D : Partition S Set.univ),
      ∀ T ∈ D.pieces, ∃ u : Supports p i T.support, ∀ k : ℕ,
        ∃ Z : System p i T.enter u k, Geometric p i T.enter u k Z ∧
          ∀ v (A : PerversePeriods.Realization (P p i T.enter u k) v),
            MixedFlags.Accepted Z A ∧ BoundaryMixed.Both Z A :=
  DeligneGeometricCurves.verified.systems p i h
```

## Extracting two criteria in Lean

In a separate Lean file, the first example gives the rank equality needed for a unique
structure compatible with all curve maps. The second reduces
the two boundary conditions on an accepted system to the
weight test on the intermediate extension.

```lean
import PeriodCurvePullbacks
import PeriodSaitoCurve

open SharpPeriods AlgebraicGeometry

example (A : CurveComparisons.Site) :
    (∃! Z, CurveComparisons.Agrees (CurveComparisons.curve 1) A Z) ↔
      CurvePullbacks.defect A = 0 :=
  (CurvePullbacks.verified.numerical A).2

example {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    {l : ℕ} {k : ℕ → ℤ} {d : ℤ} (T : MixedFlags.System P l k)
    (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D) :
    BoundaryMixed.Both T D ↔ SaitoCurve.ImageTest T D h :=
  (SaitoCurve.verified.weights T D h).2.2
```
