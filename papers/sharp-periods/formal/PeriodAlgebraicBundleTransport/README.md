# Analytic variation of the de Rham comparison

`SharpPeriods.AlgebraicBundleTransport.verified` proves `Claims`. The diagram Gauss–Manin connection exists on a dense open set and is arithmetic. On any open set where the hypotheses of `solves` hold, integration against a parallel family of ordinary homology classes gives a horizontal functional.

The hypotheses of `solves` are a smooth affine complex base, a finite diagram `S` of smooth relative affine algebras, a `Ready` basis in degree `k`, and a family `b` of ordinary total singular homology classes parallel over an open set. Here `Parallel` uses equality of the endpoint classes in the total homology of the pullback over each path. It imposes no differentiability on the family or the paths. `FreeConnection.Solves` asserts analyticity and the dual differential equation after every holomorphic probe of the affine scheme. All period rows are obtained from the actual integration pairing on the fibers.

* `Forms` corrects absolute representatives by forms with one base differential. Their differentials then agree with the Gauss–Manin coefficient formula modulo terms with at least two base differentials.
* `Weighted`, `Extension` and `Carrier` evaluate these identities on arbitrary analytic test germs. Stokes and the commutation of weighted integration with diagram arrows give a total cocycle along one base coordinate. The two-differential terms vanish there by alternation.
* `Locus` and `Fiber` lift this cocycle to ordinary cohomology by compact exhaustion and the comparison for tame simplices. Restriction to each fiber gives the corresponding weighted sum of its periods. Homology over the path makes the two endpoint evaluations agree.
* `Column` realizes analytic weights by adjoining polynomial variables to the rings used for evaluation. `Window` constructs local coordinates and the fundamental matrix of the dual system. The weighted period is constant along each coordinate line, so the original period is recovered from the fundamental solution and its value at the center.
* `Probe` applies the chain rule and transports the result to the free algebraic connection on the scheme.

The existence of local parallel Betti sections and the descent from smooth diagrams to singular pairs are separate topological steps. The variation theorem applies to any sections satisfying the stated homological transport law.
