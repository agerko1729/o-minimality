# Base change and fiber homology

`SharpPeriods.AlgebraicBundleBase.verified` gives the two assertions in `Claims`. Integration of an absolute class commutes with any map of finite affine diagrams over a homomorphism of complex algebras. Taking the diagram of tensor products with a new base preserves the complex singular homology of every fiber.

`Change.lean` defines the canonical pullback of relative forms and their cohomology. It commutes with the total grading and is semilinear for base coefficients. `Points.lean` proves a Cartesian property in the ordinary topology. Maps into the base and the original diagram of points with equal parameter have a unique joint lift to the new diagram, continuously in any auxiliary parameter. This gives the pointwise identification with the original fibers. The root combines this with the cohomological comparison.

The pullbacks on relative cohomology are defined without a freeness hypothesis. These statements alone do not imply that algebraic cohomology commutes with arbitrary base change.
