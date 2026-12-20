# Normalized Deligne extension on a disc

The assembled statement is `SharpPeriods.BoundaryLattice.verified : Claims`.
Write \(O\) for convergent holomorphic germs at zero, \(K\) for their
fraction field and \(t\) for the coordinate. Allowed residue eigenvalues
lie in a subset \(S\) of the rationals. One can take
\([a,a+1)\) or \((a,a+1]\) for any rational \(a\). In the unipotent case
one can use \(\{0\}\).

* [Uniqueness](Uniqueness.lean) works with a general Euler operator.
  A `Normal` lattice is finite, full after inverting the parameter,
  stable under the operator and annihilated modulo the parameter by
  a product of linear factors with roots in \(S\). When positive
  integral translates of \(S\) are disjoint from \(S\), multiplying by
  a power of the parameter separates the two sets of exponents. This
  proves uniqueness and preservation under horizontal maps.
  Specialization of these maps is faithful by Krull intersection.
* [Connection](Connection.lean) identifies the induced residue on
  the convergent-germ lattice with right multiplication by the matrix
  at zero. It gives the free coordinates, basis and transformation law.
* [Meromorphic](Meromorphic.lean) specializes the results to a disc
  solution from [PeriodBoundaryDisc](../PeriodBoundaryDisc/README.md).
  A `Chart` has constant normalized residue \(B\) and meromorphic
  matrix \(U=Y(w)\exp(-w B)\). Its lattice is
  \(\{v\in K^r:vU\in O^r\}\), with basis the rows of \(U^{-1}\).
  Horizontal meromorphic morphisms between two such frames become
  constant matrices intertwining their residues, also for unequal ranks.
* [Spectrum](Spectrum.lean) proves that the factor criterion is exactly
  the eigenvalue condition. Spectral interpolation selects \(B\) as
  a polynomial in the actual deck matrix. Faithfulness proves uniqueness
  even among residues not given as polynomials.
* [Theorem](Theorem.lean) gives the original coefficient as a meromorphic
  germ and constructs charts along every algebraic meromorphic arc
  of a system satisfying `CurveTest.Test`. It works on the original
  disc with normalized rational exponents and on every unipotent
  power cover with nilpotent residue.

The lattice is an actual free module over the analytic local ring.
Freeness of its two successive filtration quotients is a further
condition, tested in [PeriodBoundaryFlag](../PeriodBoundaryFlag/README.md).
