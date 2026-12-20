# Admissible mixed systems of affine rational curves

`SharpPeriods.BoundaryRationalCurves.verified : SharpPeriods.BoundaryRationalCurves.Claims` groups three results.

* `affine` treats a finite list of arbitrary ideals of the total algebra of an affine family. In the reduced complex fiber, each minimal prime meeting the complement of a given marking must be maximal or have a component with rational function field in one variable.
* `joint` allows different affine families and different parameter maps from a common finite type test scheme. Only the fibers reached by those maps have to pass the component test. The frontier partition works simultaneously for the whole finite family and for all cohomological degrees.
* `realize` concerns an already accepted degree-one realization on a smooth base with a Betti link to the geometric pairs. If the component test and recognition of its filtrations hold on a Zariski dense open, it satisfies both disc conditions on the whole smooth base.

The first two assertions construct the filtrations and their graded polarizations without a flag hypothesis. `BoundaryDegrees.All` identifies the degree-one flags with the intrinsic mixed flags of the actual reduced affine pair. Degree zero has type (0,0), and higher degrees vanish. The degree-one construction includes the relative graph classes of singular curves. The pair can have whole components inside its marking, with no rationality or dimension constraint on those components. Absolute cohomology uses the unit ideal as marking.

In the third assertion, recognition can use the computed flags directly or an independent rational mixed structure compatible with finite additional markings and algebraic maps from punctured marked lines. The comparison uses the given link and the specified flags. It does not identify an arbitrary unrelated mixed structure from the Betti local system alone. The theorem proves the two local disc tests of `BoundaryMixed.Both`, without asserting an existence theorem for general algebraic mixed Hodge modules.
