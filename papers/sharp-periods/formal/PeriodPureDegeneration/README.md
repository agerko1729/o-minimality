# Strictness and purity for the ordinary form filtration

[`PureDegeneration.verified`](../PeriodPureDegeneration.lean)
gives a criterion for strictness of the differential in
[`PureForms.filtration`](../PeriodPureForms/README.md).
It also treats the case with diagonal Hodge numbers.

* [Lifting](Lifting.lean) proves strictness if and only if every
  homogeneous cocycle modulo the next filtration step has a
  homogeneous closed lift with the same leading component.
  This is the first-page degeneration criterion in terms of cochains.
* [Rows](Rows.lean) identifies vanishing of the cohomology of an
  associated graded with exactness of the horizontal row of forms.
  For an ordinary Čech cover the diagonal condition is the
  vanishing of $H^q(\Omega^p)$ for $p\ne q$. The vertical
  differential cannot contribute in the lowest remaining form degree.
* Under this vanishing condition the differential is strict, odd
  cohomology vanishes and the Hodge filtration in degree $2m$
  has only the jump at $m$. For a smooth diagram and a full integral
  lattice the actual integration pairing then gives opposed
  filtrations and an integral [polarization](Polarization.lean).

For any such polarization, Lean recovers the $(p,k-p)$ summands as
$F^p\cap\overline{F^{k-p}}$. Conjugation is defined by the
lattice. The bilinear form is rational on its rational span.
In the diagonal case the proof can choose a positive form using a
lattice basis. There is no claim of a cup-product identification
or of parallelism in a family. The vanishing hypotheses are
additional restrictions on the diagram.
