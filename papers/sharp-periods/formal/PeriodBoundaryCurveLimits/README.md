# Nearby mixed Hodge structures for relative affine rational curves

`SharpPeriods.BoundaryCurveLimits.verified : SharpPeriods.BoundaryCurveLimits.Claims` concerns an affine family morphism with source of finite type over the complex numbers and a closed marking. The test on a fiber requires dimension at most one. Every irreducible component meeting the complement of the marking must be a point or have a rational function field in one variable. Components contained in the marking may have positive genus.

* `fiber` identifies the Hodge types of the mixed structure constructed by `DeligneCurves` on the original relative cohomology. Only weights zero and two can occur, with Hodge types \((0,0)\) and \((1,1)\). The comparison uses the actual scheme fiber and allows nilpotents.
* `joint` constructs a simultaneous smooth frontier partition for finitely many families satisfying the test at all points reached by the parameter maps. In every degree each stratum has a graded-polarizable system with exactly the fiberwise Deligne flags. The relative cohomology vanishes in degrees at least two.
* `generic` starts from the same test on the geometric generic fiber over an integral affine parameter ring. It gives the pointwise test and the full conclusion over a dense principal open and every smaller nonempty principal open obtained by multiplying its denominator. The converse uses the pointwise test included in `Generic`.
* `given` applies without shrinking to an accepted smooth system if its fibers meet the test and both flags agree with those of `DeligneCurves`.

The constructed system works for every regular perverse realization of the same relative Betti family. `Result` proves both disc conditions. The relative monodromy filtration is the original weight filtration over both the rationals and the complex numbers. For every loop satisfying `RelativeBetti.Monodromy.Conclusion`, both the normalized logarithm and the difference \(T^e-1\) square to zero, with the rank-dependent exponent \(e\).

On a meromorphic disc the localized and intermediate differential extensions each have a unique weight filtration satisfying the corresponding test of `SaitoCurve`. In every unipotent chart the nearby gluing data exist uniquely. The limiting mixed structure has the original weights and is Hodge–Tate. These conclusions apply on the smooth strata constructed above. They do not identify nearby cohomology with the cohomology of a degenerate fiber in another stratum.

## Where to follow the proof

1. [Moving rational curves](../PeriodBoundaryCurves/README.md) builds the variation from a labeled normalization. The [splitting criterion](../PeriodBoundarySplitting/README.md) detects nontrivial extensions by ratios of differences of marked coordinates.
2. [Descent by trace](../PeriodBoundaryTrace/README.md) removes labels on proper surjective étale covers. [Generic affine pairs](../PeriodBoundaryPointSpread/README.md) provides the geometric construction over a principal open.
3. [Comparison with Deligne's structures](../PeriodBoundaryCurveHodge/README.md) and [the scheme family theorem](../PeriodBoundaryGeometricSystem/README.md) identify both filtrations on each stratum. [The generic criterion](../PeriodBoundaryGenericSystem/README.md) explains the passage between geometric generic and complex fibers.
4. [The residue comparison](../PeriodBoundaryTransport/README.md) identifies the logarithm on the actual Betti stalk. [Hodge–Tate specialization](../PeriodBoundaryDiagonal/README.md) reduces the limit theorem to C1. The short weight range then forces the square of the logarithm to vanish.
