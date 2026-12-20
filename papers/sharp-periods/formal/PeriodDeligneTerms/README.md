# A scheme diagram with pure terms

`SharpPeriods.DeligneTerms.verified` gives a mixed Hodge structure on the ordinary relative Betti cohomology of a pair whose homology is computed in the indicated degree by a finite diagram of pure schemes. `Pure X` requires smoothness, quasi-compactness, separation, strictness of the intrinsic form filtration and opposedness of its steps on the integrated absolute cohomology of $X$. These ordinary form assumptions are intended for smooth proper terms. They refer to individual schemes and can be proved on independent affine covers.

Compatible finite covers exist when each scheme has the affine-neighborhood property. `grid`, `model` and `resolution` build the diagram of chart rings and all comparison maps from scheme morphisms. `weight` identifies the weight filtration using only the outer diagram and its map on Betti cohomology. `computes` characterizes the Hodge filtration by representatives of prescribed ordinary form degree.

This theorem assumes formal cancellation and rational coefficients in the scheme diagram, its resolution of relative homology in the desired degree and finite generation of integral homology of the original pair. It does not assert existence of a pure resolution for every scheme pair.
