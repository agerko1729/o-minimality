# Transported pairings on algebraic strata

`SharpPeriods.Bundle.verified` collects the compactness, local monodromy, covering and graph conclusions. The graph has the real and imaginary parts of every component, with the branch domain included in the parameter relation.

* `Atlas.Regular.graph` uses algebraic frames on a locally embedded base, an algebraic pairing, and a projective compactification with local logarithmic gauges. Its `Stratum.Single` hypothesis fixes an initial class at each starting point and asks only for agreement of the transported pairings at the endpoints of paths. `Atlas.Regular.flat_graph` takes a single flat section.
* `Flat.pull` verifies flatness and pulls back horizontal germs on a stratum of any codimension. `implicit` uses a principal open and a nonsingular parameter Jacobian. `LogGauge.frame` contracts a logarithmic one-form against the induced tangent fields. `Frame.extension` computes the inverse change of frame. Rational residue exponents give quasi-unipotent monodromy. Real exponents suffice for definability.
* `Projective.compact`, `EtaleAt.lifts` and `etale_cover` produce finitely many discs from pointwise charts. `Patch.coefficients` and `Patch.budget` give the local differential chain and semialgebraic incidence. `Patch.continued` implements path lifting and rational recovery before `Covered.definable` projects the auxiliary variables.
* `Stratum.Period.definable` also accepts rectangular presentations, transverse spectral tests and arbitrary readouts definable in the analytic language.

The compactification criterion takes the local algebraic logarithmic extensions and the residue or monodromy condition as input. It does not construct these for every abstract Gauss–Manin connection. No disc sizes, analytic bounds or finite atlas are required from the caller.
