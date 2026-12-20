# Higher cohomology of the surviving rational curves

`SharpPeriods.BoundaryVanish.verified : SharpPeriods.BoundaryVanish.Claims` proves that complex relative cohomology in degrees at least two vanishes for the affine pairs of `PeriodBoundaryIntrinsic`. It applies both to an individual pair and to the actual topological pair in each scheme fiber satisfying `BoundaryOff.At`.

The proof removes fully marked components by integral excision. On the remainder, simultaneous normalization and added marks identify the relative cohomology with a finite product of punctured-line groups. Those groups vanish in these degrees by the de Rham computation on marked lines. Removing the extra finite marks is harmless in degrees at least two, and the reduction to the ordinary complex fiber is by the cohomology pullback of a homeomorphism of pairs.

The vanishing statement concerns complex cohomology. It does not assert that integral homology has no torsion.
