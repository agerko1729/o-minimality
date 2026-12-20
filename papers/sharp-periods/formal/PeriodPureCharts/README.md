# Smooth schemes of complex dimension one

`SharpPeriods.PureCharts.verified` constructs a conformal atlas for the complex points of a smooth separated quasicompact curve. On the absolute degree-one Betti space it proves that the intrinsic first step consists of classes having local holomorphic primitives. More precisely, it proves **containment** in the space `PureDisk.periods`. That space is independent of the choice of algebraic charts. When the space of complex points is compact, the first step is isotropic for the singular cup product and every nonzero class in it has nonzero product with its conjugate.

* `Rational` expresses changes of algebraic coordinates locally as fractions of regular functions. It proves holomorphicity of transitions and independence of the atlas.
* `Framed` passes from a standard smooth coordinate sheet with one independent variable to a conformal chart. The coordinate parameter is the evaluation of an actual regular function.
* `Dimension` obtains such sheets from the scheme-theoretic relative dimension, using the rank of Kähler differentials.
* The main module applies these constructions to the absolute degree-one filtration of the natural Čech diagram and invokes the singular cup relations. Separatedness supplies the Hausdorff property.

Compactness of the complex points is distinct from quasicompactness of the scheme. No dimension equality for its Betti cohomology is used to prove these relations.
