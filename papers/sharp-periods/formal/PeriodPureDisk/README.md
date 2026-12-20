# Cup relations for compact Riemann surfaces

For a conformal atlas, `periods` consists of classes represented by singular cocycles that locally measure the change of a holomorphic function between the endpoints of each edge. Theorem `SharpPeriods.PureDisk.verified` proves that this subspace is isotropic for the singular cup product. On a compact Hausdorff surface the product of the conjugate of a nonzero such class with that class is nonzero. In particular the subspace meets its conjugate trivially.

* `Simplices` proves that local equalities on all sufficiently small simplices imply equality of the represented classes by subdivision.
* `Primitives` cones continuous simplices in a convex chart to construct a primitive for every locally closed one-cochain there.
* `Atlas` restricts conformal charts to disks and proves agreement of the local increments.
* `Area` converts a singular primitive of the product with the conjugate to the local functions in `PurePositive`. Stokes' theorem forces all holomorphic branches to be locally constant.
* `Isotropy` uses a holomorphic antiderivative of the product of one local potential with the derivative of the other. Correcting the product cochain by this potential gives compatible edge values. Their differential agrees with the cup product on small triangles.

The two relations concern period classes with local holomorphic primitives. They do not by themselves identify this space with an algebraic Hodge filtration or determine its dimension.
