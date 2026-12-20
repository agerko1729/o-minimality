# Geometric systems of degree zero and finite monodromy

[`FiniteHodge.verified`](Theorem.lean) constructs a pure rational
variation on every regular realization of degree-zero cohomology
of an algebraic pair. It has type (0,0). The bilinear form is the
sum of products on the path components disjoint from the boundary,
as constructed in [RelativeBetti.Zero](../PeriodRelativeBettiZero/Form.lean).
The form is integral without scaling, and the unique comparison with
the canonical algebraic realization preserves it.

In all degrees, a parallel, symmetric positive integral form exists
exactly when the Betti monodromy is finite. [Transport](Transport.lean)
and [Invariant](Invariant.lean) sum a lattice pairing over the
transports to one point per path component. [Bounds](Bounds.lean)
proves finiteness in the converse direction by bounding integral
matrix entries. [RankOne](RankOne.lean) applies the criterion
automatically in rank at most one.

For finite monodromy, [Filtration](Filtration.lean) constructs the
algebraic subbundles for a single Hodge type (a,a), and
[Polarization](Polarization.lean) realizes the form on the weight
quotient. [Results](Results.lean) gives comparison for each choice
of a. In positive degree this construction exhibits a polarizable
structure on the local system. It does not identify such a choice with
the Hodge filtration induced by the original variety.
