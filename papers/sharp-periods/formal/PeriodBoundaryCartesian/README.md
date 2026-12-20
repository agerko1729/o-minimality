# Change of scheme presentation

`SharpPeriods.BoundaryCartesian.verified : SharpPeriods.BoundaryCartesian.Claims` compares two ways of restricting a relative family to the same smooth base.

* `Transfer` works with a Cartesian square of schemes and inverse-image equality of the marked sets on complex points. The fiber map is an actual scheme isomorphism. Pullback preserves the Deligne filtrations for the actual relative cohomology of curves. Strictness and surjectivity give equality of the two images.
* `Theorem` compares an iterated restriction with a single restriction. Commutation on the relative topological pairs gives the exact identity on singular cohomology. Transport of the integral system then preserves graded polarizations, both filtrations, the variation conditions and both disc tests.

The assertion concerns stable restrictions. The marked schemes need only agree as sets of complex points. The transfer of the Deligne flags uses the dimension bound in `BoundaryCurveSystem.Realizes`.
