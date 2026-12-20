# Mixed Hodge structures for affine curves with rational normalization

`SharpPeriods.DeligneNormalizedLine.verified` applies to a complex algebra R and an ideal I. The model gives a finite injective birational map from R to the ring of a punctured affine line. The marking V(I) must contain the conductor locus and have a finite nonempty inverse image. The model lists this inverse image without repetitions. The comparison concerns the ordinary relative cohomology of the complex points of Spec R and Spec(R/I).

The map to the original pair from the marked normalization induces an isomorphism on integral homology in every degree. In degree one, `mixed` and `graded` construct a mixed Tate structure. `polarized` gives polarizability of its grades. Its Hodge and weight steps are inverse images of the logarithmic and endpoint steps under the actual cohomology pullback. The splitting criterion tests the original integral lattice.

All algebraic maps of these pairs are strict morphisms. For dominant maps the proof uses the universal property of normalization. For non-dominant maps it proves a lifting theorem by lying over and constancy of an algebraically dependent parameter. Thus `independent` applies even to unrelated choices of normalization map, coordinates, punctures and marks. The group does not assume any Hodge data or comparison map as input.
