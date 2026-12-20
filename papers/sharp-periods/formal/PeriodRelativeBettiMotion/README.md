# Ambient isotopy of the complex plane

`SharpPeriods.RelativeBetti.Motion.labeled` is a parametric isotopy
extension theorem. The parameters belong to a metric space B. Each
time and parameter gives a finite subset of the complex plane. Assume
upper and lower continuity, a uniform finite bound on cardinality
and constant cardinality along *each time interval*. The theorem
constructs a family of homeomorphisms starting at the identity and
carrying all continuous subconfigurations along the motion. The
maps and their inverses depend jointly continuously on all variables.
The cardinality can drop as the transverse parameter varies.

`polynomials` applies this to any finite family of nonzero univariate
complex polynomials of fixed individual degrees with continuous
coefficients. Its discrete condition concerns only the number of
distinct roots of the product. It preserves the zero sets of all
labels, including at common and multiple roots.

## Proof

* `Tracks` expresses the two parts of continuity in the Vietoris
  topology. `tracks_roots` proves these from the Cauchy bound for
  a polynomial and its factorization over the complex numbers.
* `update` is the identity plus a displacement of Lipschitz constant
  at most one half. The displacements use maxima of truncated cones
  over pairs of positions. At a sufficiently small scale they move
  separated points exactly, and they depend continuously on unordered
  configurations.
* `radius` and `tick` use distances to closed sets of bad scale
  choices. `move` is a composition of updates with a locally
  bounded number of steps wherever the scale is positive.
* `approaches` handles a vanishing scale at a stationary configuration.
  Updates stay inside disjoint small neighborhoods of its points.
  The resulting bound is uniform in the number of compositions.
* `next_lift` makes configurations of one more cardinality stationary
  after pulling them back through the preceding homeomorphisms.
  The stationary configurations from earlier steps remain fixed.

These results are topological. They assert no algebraicity,
semialgebraicity or quantitative complexity of the homeomorphisms.
