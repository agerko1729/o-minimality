# Euler eigenvalues in one variable

`SharpPeriods.SpecializationKummer.verified : Claims` gives a
rational Euler eigenvalue for every eigenvector of a Weyl module
on the affine line satisfying the
[conic Frobenius criterion](../PeriodSpecializationCenter/README.md).
The coefficient field can be any field of characteristic zero.

If the eigenvalue is not integral, the positive multiplication
powers and the negative differentiation powers of an eigenvector
give a linearly independent family. The Weyl commutator computes
the actions on this family and shows that its integral span is
stable over any coefficient ring containing the eigenvalue.

`capture` places the intersection with any fixed model in such
an integral span over a finitely generated ring. `divisible`
uses the homogeneous single-coordinate relation, cancellation
of equal multiplication and differentiation powers, and one
nonzero polynomial coefficient. It shows that a falling factorial
of the eigenvalue is divisible by p in this one ring for every
sufficiently large prime. Its order is allowed to depend on p.

In each residual field the eigenvalue is therefore the image of
an integer. `fixed` applies the
[Frobenius rationality theorem](../PeriodSplit/README.md).
