# From algebraic curves to all meromorphic discs

`SharpPeriods.BoundaryRegular.verified : Claims` starts with a matrix
one-form on a finite-type complex algebra and the algebraic curve
condition `CurveTest.Test`. Along **every** point over the field of
convergent meromorphic germs it proves rational regular singularity.
The point may approach infinity or run entirely inside a singular
locus. For an analytic punctured-disc representative, the result
gives actual fundamental solutions, quasi-unipotent monodromy, and
charts for the Deligne lattice from
[PeriodBoundaryLattice](../PeriodBoundaryLattice/README.md).
No algebraic equation for the input disc is required.

* [Gauge](Gauge.lean) derives a residue annihilator of degree \(r\)
  on *every* stable full finite lattice for a rational regular
  equation of rank \(r\). It compares their analytic monodromies
  by invertible meromorphic gauge transformations.
* [Hull](Hull.lean) takes the smallest stable lattice containing
  \(O^r\). Initial segments of the annihilator applied to standard
  vectors generate it, first modulo the uniformizer and then over
  \(O\). If the Euler coefficient has pole order at most \(m\),
  this lattice lies inside \(t^{-mr}O^r\). Changing the coefficient
  by an element of \(t^{mr+1}\operatorname{Mat}_r(O)\) preserves
  rational regularity in both directions. In the regular case the
  two hulls and the induced residue on them agree.
* [Adic](Adic.lean) controls arbitrary normalized lattices as the
  matrix coefficients converge in the \(t\)-adic topology.
* [Theorem](Theorem.lean) strengthens the perturbation of
  [PeriodRelativeBettiDisc](../PeriodRelativeBettiDisc/README.md)
  to arbitrarily high order. Passing first to the image algebra and
  then to a nonempty standard smooth open preserves every equation
  vanishing on the original germ. The approximating algebraic arcs
  converge on every regular function. The Euler derivative preserves
  approximation order. The finite jet theorem transfers regularity
  from an algebraic arc to the original point.

The explicit exponent \(mr+1\) concerns the hull containing the
standard frame. The local constancy statement for an arbitrary
normalized lattice uses its own comparison with the standard lattice.
