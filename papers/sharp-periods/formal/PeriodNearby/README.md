# Rational exponents of transverse Euler operators

[`SharpPeriods.Nearby.periods`](Theorem.lean) handles algebraic
connections on implicit étale patches. Start with a finite generic
extension of a rational function field. Restrict the connection to
that field and choose a principal realization in a generic basis.
On a projective atlas for the denominator, each transverse system
may be built by the rules in [Origin](Origin.lean).

* An [interval of a filtration](Filtration.lean) has a finite full
  initial lattice, stable intermediate pieces, and a last piece
  contained in the parameter times the first. On each successive
  quotient the Euler operator minus a rational exponent is nilpotent.
  Composition gives an annihilator of the residue.
* [Subobjects and quotients](Morphisms.lean) inherit regularity and
  rational exponents. For an [extension](Extension.lean) the proof
  lifts generators of the quotient lattice, clears the errors and
  relations by a single power of the parameter, and constructs a
  lattice in the middle term. The exponents of the lifted part
  shift by that power.
* [Ramified descent](Valued.lean) works even when the extension of
  discrete valuation rings is infinite. The comparison intertwines
  Euler operators with scale $1/e$ and has a linear left inverse
  after scalar extension. The residual factors downstairs have
  exponents $(q+j)/e$ for $0\le j<e$. The proof descends finite
  generation by reflecting integrality and clearing a common
  denominator upstairs.

The theorem allows every semialgebraic branch restriction, including
cuts inside the exceptional locus of the generic basis. It requires
path independence only for the specified evaluation. The resulting
graphs belong to the analytic structure. The proof does not construct
the nearby-cycle filtration of a general mixed Hodge module.
