# Cyclic descent of the Deligne extension

`SharpPeriods.BoundaryCyclic.verified : SharpPeriods.BoundaryCyclic.Claims` is the closed target. The ring `O` consists of convergent complex analytic germs at zero. Its fraction field `K` consists of the meromorphic germs. The connection on rows is \(v\mapsto \theta v+vA\), with \(\theta=z\partial_z\).

Suppose \(P\) is a normalized lattice of nilpotent residue after the degree \(e>0\) power cover. Then `down e j P` consists of the meromorphic rows \(x\) for which \(z^{-j}x(z^e)\in P\). It is the unique Deligne lattice for the exponent interval \([a,a+1)\) when \(j=\lceil ea\rceil\), or \((a,a+1]\) when \(j=\lfloor ea\rfloor+1\). Here \(a\) is rational. The operators are on sections, so the exponents are residues of the connection.

* `Invariant` proves holomorphic and meromorphic descent via local power roots and the removable singularity theorem.
* `Characters` constructs all cyclic character projections. Uniqueness of the normalized lattice implies rotation invariance. Each projection preserves this lattice and all pulled subspaces.
* `Descent` proves finite generation, fullness, stability, the residue exponents and the formula after a complete cycle of shifts.
* `Theorem` translates freeness of all double grades into distributivity of intersection with the lattice over sums of steps. Projecting the two terms of a decomposition proves descent. Summing over characters proves the converse.

On a single punctured disc, `all` identifies the ramified freeness test with freeness on every left-closed normalized extension. `finite_test` needs only the shifts \(j=0,\ldots,e-1\) for a known unipotent cover. `interval` also gives every right-closed extension. No equality between the test on one arbitrarily chosen interval and the ramified test on a single disc is required.
