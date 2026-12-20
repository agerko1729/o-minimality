# Curves covered by two possibly different affine schemes

`SharpPeriods.PureDuo.verified` accepts an affine cover by two opens and their affine overlap, specified by algebra maps that may have different source rings. The two dimension computations in `Data` refer to ordinary kernels and cokernels of the restriction differences on functions and one-forms. With the stated smoothness, dimension, separation and compactness assumptions these computations imply the integral Hodge theorem in all degrees including the singular cup polarization.

`Rows` identifies the kernels and cokernels with the appropriate Čech groups. `Atlas` constructs the actual scheme-theoretic cover, proves transport along isomorphisms and shows how to read smooth relative dimension from the two charts. The main module combines these results with `PureDiamond`.

This criterion requires no separate degeneration hypothesis or computation of the exterior derivative on the overlap.
