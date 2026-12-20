# Opposition in degree one and the rank-two Riemann form

`SharpPeriods.PureOne.verified` proves that on a smooth compact scheme pair over a point, the first Hodge step in degree one has dimension at most half the Betti number. Opposition holds in degree one if and only if equality holds. The compactness hypothesis concerns the analytic complex points as well as the underlying scheme.

For every projective reciprocal hyperelliptic curve described by `PureHyperelliptic.Data`, `scheme` proves strictness and opposition in **every degree**. The result needs no symmetry of the branch polynomial. `isomorphic` and `fiber` pass it to isomorphic smooth schemes and actual geometric fibers, with their integral Betti conjugation.

In rank two, `Area` and `Elliptic` prove that the opposed line determines a unique positive alternating integral form taking the value one on some pair of lattice vectors. The lattice determinant gives such a form up to sign. An opposed generator and its conjugate span the space, and positivity settles the sign. `rank_two` applies this argument to the actual degree-one integral lattice whenever the Betti number is two and the first Hodge step is a line. `elliptic_scheme` and `elliptic_fiber` give integral polarized Hodge structures for every genus-one reciprocal model.

In higher genus this group proves opposition and polarizability outside degree one. `PeriodPureHyperHodge` supplies degree-one polarizations for models with the stated rotation spectrum. The rank-two argument does not identify the form with a geometric cup product.
