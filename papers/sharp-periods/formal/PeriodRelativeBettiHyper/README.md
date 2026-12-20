# Singular cohomological descent

The entries are `SharpPeriods.Hyperdescent.Submersion.verified` and
`SharpPeriods.Hyperdescent.Coskeleton.verified`. Each has the closed
type `Claims` in its respective namespace.

The first theorem treats any morphism of finite-type complex schemes
for which every converging sequence of complex points in the target
has a subsequence lifting to a converging sequence above the same
limit. The augmentation from the total singular chains of its Čech
nerve induces an isomorphism on complex singular homology.

The second theorem treats a truncated augmented simplicial scheme.
Input consists of finite type at each level and the same lifting
property for the maps to matching spaces. The theorem gives the
augmentation comparison for the simplicial coskeleton at each
available level, in every degree. Level zero is the scheme being
resolved. Level j for j > 0 has j ordered vertices. The comparison
of mapping cones in `PeriodRelativeBettiCone` also identifies the
relative homology for a map of such resolutions over an embedding.

## Proof

- `PeriodRelativeBettiComplex` develops alternating chain maps,
  first-quadrant total complexes and the comparison by rows or columns.
  An element of a fixed total degree has only finitely many relevant
  entries.
- `PeriodRelativeBettiNerve` proves a local-to-global filling theorem
  using subdivision and an induction on degree for unions of open sets.
  Closed maps with neighborhood deformations of each fiber admit
  comparison with the fiber diagrams. A second Čech direction allows
  the use of a smaller proper cover.
- `PeriodRelativeBettiSubmersion` constructs that refinement over a
  target chart. Convergent lifting gives a uniform bound locally on
  the needed affine lifts. Intersecting with the corresponding closed
  ball gives a compact semialgebraic source. A single product of
  coordinate charts contains the whole fiber to be deformed.
  Independent choices of charts for the fixed vertices let the source
  and target be nonseparated.
- `PeriodRelativeBettiHyper` compares adjacent coskeleta. Independent
  next-level matches lift simultaneously after passing to a subsequence.
  Factorization of monotone maps extends injective-face data to all
  degeneracies. The horizontal prism contracts the positive Čech rows
  onto their diagonals. The columns satisfy the preceding scheme
  theorem. This proves the result by induction from the constant
  augmented diagram.

The results concern the Betti complexes. They use no de Rham
comparison, filtration, period cost, or assumptions on the smoothness
of any term. The construction of hypercovers satisfying the hypotheses
is in `PeriodHypercover`.
