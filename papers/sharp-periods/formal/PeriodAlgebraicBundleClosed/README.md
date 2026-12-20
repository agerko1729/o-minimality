# Completed classes on a smooth affine stratum

`SharpPeriods.AlgebraicBundleClosed.verified` identifies the completed relative Čech cohomology of a singular diagram with any regular algebraic model of its Betti cohomology. It gives a unique linear equivalence on the whole chart, preserving the period evaluation and the covariant derivative in every direction. The base must be smooth with a coframe. The hypotheses include `AlgebraicBundleEnvelope.Piecewise`, a model in the degree under study and local models in lower degrees.

`free` first compares a frame on a dense open. `surjective` extends surjectivity by using the projective, connection-stable image. `ann_dense` and `step` prove injectivity by specialization in lower degrees. The proof ends on the original chart and does not delete an exceptional locus. The scheme-level application in `PeriodAlgebraicBundleIntersections` constructs the local models automatically.
