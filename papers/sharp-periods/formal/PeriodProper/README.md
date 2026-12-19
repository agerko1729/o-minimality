# Arithmetic of smooth projective connecting maps

`SharpPeriods.Proper.verified : Claims` gives finite dimension, arithmetic nilpotence in suitable integral models, and unrestricted graph definability for a smooth projective diagram. The arithmetic result holds for differential subquotients and every chosen basis.

- `Charts` descends ordinary coordinate rings and their principal-open localizations to every subring of the ground field containing a fixed finite set.
- `Forms` proves that alternation and localization commute. The proof clears torsion even if a chart restriction has a kernel.
- `Comparison` identifies the Čech complexes of integral relative forms with the localized modules of `PeriodSheaves`.
- `Reverse` extends derivatives through localizations by using the dual numbers. The proof constructs the inverse relative transition matrix.
- `Atlas` uses standard smooth presentations on the ordered projective opens and their nonempty intersections. `Boundary.family` builds a diagram using the given chart restrictions. For ordinary differential forms `no_boundary` proves the compatibility. For logarithmic forms the marked parameters must pull back in both directions to products of marked parameters and units, with the indicated parameters regular.
- `Theorem` proves `Atlas.coherent` over the supporting rings and `Atlas.finite` for the entire connecting module in characteristic zero. `Origin.frame` produces a finite basis with arithmetic nilpotence. `Geometric.admissible` gives the chart criterion of `PeriodGeneral`.

## Scope

The input over the function field is an algebraic diagram. The projective rings come with normalized coordinate ratios, generation after inverting their product, and localization on intersections. Each affine ring has a presentation with an invertible Jacobian in the sense of `Spread.Smooth`. Neither coherent finiteness nor an integral spread is required as input. Identifying a transported section with a horizontal germ for the resulting connection is a separate comparison question. The proof does not assert existence of a smooth projective compactification or a normal crossing boundary for every algebraic family.
