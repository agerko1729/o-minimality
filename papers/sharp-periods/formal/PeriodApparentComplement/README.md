# Paths in the complement of a divisor

`SharpPeriods.ApparentComplement.verified` proves density and local path lifting for the map on complex points of a principal open in a smooth affine scheme with exact differential coordinates. The defining function must be a nonzerodivisor. The map need not be surjective. Given a neighborhood of a base point, any two points above a sufficiently small neighborhood can be joined above the original neighborhood.

`joined` treats the complement of the zero set of a holomorphic function on an open convex set in complex coordinate space. The restriction to the complex line through the endpoints has only countably many zeros. A small quadratic bend of the segment stays in the open set and avoids all these zeros for a suitable choice of its real height. `nearby` transports this path through an analytic inverse germ. `join_up` lifts it to the principal localization by evaluating fractions.

Density is proved separately by finding a nonzero coordinate polynomial divisible by the defining function. The resulting topological criterion `ConnectedLift` is formulated independently of schemes.
