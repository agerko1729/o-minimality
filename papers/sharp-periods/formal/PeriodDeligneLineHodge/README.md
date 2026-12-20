# The mixed Hodge structure of a punctured line relative to marked points

The closed theorem `SharpPeriods.DeligneLineHodge.verified` treats distinct finite punctures and a nonempty finite set of distinct marks avoiding the punctures. The compactification also has a puncture at infinity. The underlying cohomology and integral lattice are those of the ordinary topological pair, in degree one.

* `weight_eq` identifies weight zero with the classes from functions on the marks. By `loops` this is the annihilator of every absolute loop.
* `simple` identifies the first Hodge step with integrated one-forms having at most simple poles at the punctures including infinity, with zero relative component. This description uses any finite algebraic presentation. By `units` it is also the span of the path integrals of logarithmic differentials of all regular units.
* `mixed`, `graded` and `polarized` give the mixed structure, types (0,0) and (1,1), and integral polarizability of the grades.
* `natural` applies to every map of pairs induced by a regular map of the open curves. Strictness follows by the general mixed Hodge morphism theorem. `identifies` gives equality of both filtrations under any such isomorphism.

The simple-pole and endpoint descriptions give these steps directly on the original pair. They do not assert that the complex complement splits the extension over the rationals, or identify a general Saito direct image.
