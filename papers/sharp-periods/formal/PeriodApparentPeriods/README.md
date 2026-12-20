# Relative cycles and apparent poles

`SharpPeriods.ApparentPeriods.verified` gives a finite differential lattice from a generic arithmetic free realization of the relative cycles of a `GeometricPeriods.Pair`. The stable family is defined on a smooth scheme. The free realization need only live on a principal dense open of a coframed smooth affine scheme mapping to that base.

A `Link` identifies the relative Betti cycles fiberwise with the dual of an algebraic connection and sends local flat cycle sections to horizontal sections. `ofTransport` constructs it from agreement of the two path transports, and `compatible` uses a realization on a compatible base change. Local cycle classes through a basis give an entire flat basis by linearity and uniqueness of travel. It trivializes the connection above a small neighborhood of every point of the original base. The analytic and algebraic extension results then yield `lattice`.

For a link on the whole base, `Link.image` constructs the actual shifted derived realization of the relative image. `Link.period` verifies that its periods at every point equal evaluation on the supplied cycle identification. This step uses the dual cycle frame to identify the cohomology germs in both directions. The finite lattice alone is a module on the coordinate ring. Sheafification, continuation across the divisor and gluing are separate.
