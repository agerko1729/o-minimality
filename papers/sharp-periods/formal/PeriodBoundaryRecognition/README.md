# Admissibility of a given smooth realization from its ordinary fibers

`SharpPeriods.BoundaryRecognition.verified : SharpPeriods.BoundaryRecognition.Claims` applies to a smooth mixed system on any smooth algebraic base. The required link identifies its Betti system integrally with relative degree-one cohomology of a specified affine family pulled back by a map of bases. It can be the canonical link of a stable pullback.

On the complex points of a Zariski dense open, the irreducible components of the reduced affine fibers meeting the unmarked locus must have rational function field in one variable. On that open, the two filtrations must come from mixed structures compatible with forgetting finitely many marks and with maps from marked punctured lines. This is `Recognizes`. By `read_iff` it is equivalent, under the rationality condition, to matching the computed intrinsic weight and Hodge flags. The candidate variation may use any strictly increasing list of weight centers.

`dense` proves both disc conditions on the **entire** smooth base for any accepted realization of the given system. Neither rationality of the exceptional fibers nor recognition of their filtrations is required. `reached` also allows combining different affine recognition problems on open subsets by `BoundaryRestriction.dense`.

The proof identifies the original topological fiber, the rebased fiber and the reduced ring coordinates by functoriality of cohomology. It then constructs admissible mixed systems on smooth pieces of small affine neighborhoods, compares their actual flags and applies descent. Existence of the given smooth variation across exceptional fibers is an input here. `PeriodBoundaryIntrinsic` supplies existence on strata without such an input.
