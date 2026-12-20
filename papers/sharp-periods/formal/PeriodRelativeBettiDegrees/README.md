# One finite bound for all degrees

`SharpPeriods.RelativeBetti.Degrees.verified` produces an integer n,
a smooth affine hypercover of height n + 2 and one finite smooth
algebraic stratification for each finite-type complex family with
a closed subscheme. Integral and complex relative singular homology
vanish in degrees at least n on every fiber. The same diagram
computes all the remaining Betti degrees and their transport.
On each stratum, and after every finite-type change of base into
it, the derived direct image of the restricted pair has zero
cohomology sheaves in degrees at least n.

The proof uses finite covers by open stars on triangulated
semialgebraic sets and Mayer–Vietoris on affine intersections.
Degree-zero integral homology implies that each algebraic piece
has finitely many path components. On a component the relative
homology groups are isomorphic along paths, giving a uniform
bound over the whole base.

`Degrees.diagram` also bounds all nonvanishing degrees of any
fixed finite affine ring diagram simultaneously on its fibers.
This bound can exceed n. A truncated hypercover can have extra
classes above its comparison range. No numerical complexity
bound or identification of those extra classes is asserted.
