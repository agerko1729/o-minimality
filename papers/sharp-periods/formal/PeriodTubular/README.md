# The Thom isomorphism of a complex normal coordinate

`Tubular.Context` supplies a tube over the zero fiber of a continuous coordinate, together with semialgebraic descriptions of the ambient space and that fiber. `Tubular.verified` constructs such a tube for local homeomorphisms from a metric space. The relative complex is the cone of restriction to the complement.

* `Cone` calculates the relative cohomology from two local primitives and their jump. It proves that primitives with the required equations exist for every relative cocycle.
* `Retraction` supplies the diagonal maps on the slit and half-disc sectors from the same retraction. It identifies the cohomology of the two components of the overlap with a product of two copies of the fiber cohomology.
* `Theorem` applies excision to the tube and the complement. `Context.thom` identifies total fiber cohomology with total relative cohomology. `Context.compute` specifies this isomorphism on any choice of local primitives. `Context.read_tube` reduces the calculation to ordinary restriction when both sector classes come from the tube.

The jump uses the primitive on the disc cut along the positive real ray minus the primitive on the disc cut along the negative real ray. The class above the real axis contributes positively and the class below negatively. The statement concerns total cohomology with complex coefficients and uses no analytic normalization factor.
