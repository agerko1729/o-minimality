# Gauss–Manin cohomology on finite algebraic diagrams

`SharpPeriods.Cartan.verified : Claims` gives arithmetic nilpotence for differential subquotients of the relative de Rham cohomology described here. Together with restriction of scalars and the Katz argument, it yields graph definability on a principal open of an étale patch.

## Construction

- `Forms` and `Pullback` use the values of a form on words in a local tangent frame. They prove the exterior product rule, the square-zero identity and the chain rule for a varying closed coframe. In characteristic zero, skew symmetry forces repeated-index coefficients to vanish.
- `Diagram` implements the signed cochain differential on comparable patches. `Separated` and `Curvature` compute its first three components in base degree, with both contractions from changing the horizontal lifts.
- `Connection` identifies the induced map on relative cohomology with the connecting map, independently of the absolute lift. Curvature is an explicit coboundary on relative cocycles.
- `Integral`, `Degrees` and `Coherent` use two filtrations. In Čech degree the diagonal differentiates ordinary coefficients. In relative form degree the diagonal is the signed Čech differential. Finite generation of its cohomology implies finite generation of the image of integral classes in field cohomology.
- `Theorem` descends prime divisibility to differential subquotients. Each class may be spread out over its own finitely generated ring. A single integral model whose classes span also gives the separate `Gauss.Origin` criterion when the charts have ordinary horizontal lifts.

## Hypotheses

`Data.Absolute` specifies commuting local derivatives, scalar-compatible pullbacks, closed transition coframes and base lifts. `Data.Absolute.Spread` requires integral models with finite coherent cohomology and a derivative test on each patch. `horizontal_of_coordinates` verifies the test using étale coordinates. There is no assumption on singularities, residues, monodromy or primes in the graph criterion. This module works with an explicit algebraic diagram. A comparison to a scheme or a topological cycle representative is a separate input when needed.
