# All degrees and all morphisms of marked smooth open curves

`SharpPeriods.PureAll.verified` gives a canonical effective mixed Hodge structure with integral graded polarizations in every relative cohomological degree for every closed algebraic marking of a curve with a smooth integral projective compactification. The marking on complex points is finite or the entire curve. `PurePunctured.complement` supplies the compactification for the complement of any finite subset of a smooth integral projective curve.

`Degrees` uses the logarithmic period construction of `PeriodPurePunctured` in degree one. Degree zero has type (0,0). Degree two has type (1,1) and vanishes when any points are removed. All higher degrees vanish. `Marking` extends every morphism of the open schemes uniquely between their compactifications by `PeriodDeligneProperExtension`. The mixed structure is independent of the compactification, and every map carrying the marked locus into the marked locus induces a strict morphism of mixed Hodge structures. For finite markings use the methods `mixed`, `effective`, `graded`, `functorial` and `agrees_mixed`. For arbitrary closed algebraic markings use `relative`, `marking`, `all_maps` and `relative_independent`.

The construction does not assert existence of a compactification of an arbitrary scheme or the variation of these structures in a family.
