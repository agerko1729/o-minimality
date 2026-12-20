# Projective models of reciprocal monic equations

`SharpPeriods.PureMonicProj.verified` constructs a proper standard graded Proj for every `PureMonic.Data m d`. It proves that the Jacobian condition is equivalent to smoothness and gives the integral Hodge conclusions for each smooth model. The transfer statements work for isomorphic schemes and smooth absolute fibers.

* `Coordinates` uses the sections `1,x,…,x^d,y` and constructs the coordinate algebra inside a polynomial ring over the overlap algebra.
* `Ratios` and `Images` identify the two affine coordinate algebras and their common Laurent algebra from normalized section ratios.
* `Reduction` bounds the polynomial degrees after reducing powers of the root. It compares the expansions on the two charts.
* `Polynomial` and `Cover` lift the resulting relation to the homogeneous ideal calculation. They show that the standard opens defined by the first and last powers of the coordinate cover Proj.
* `Atlas` identifies the chart maps and the actual scheme intersections.

Smoothness is the only additional hypothesis for the Hodge result on the projective model. Compactness of the space of complex points follows from `PureCompact`.
