# Algebraic curve tests for freeness

`SharpPeriods.BoundaryDensity.verified` proves a reduction from convergent meromorphic germs to algebraic arcs. Start with a finite type complex algebra `R`, a matrix connection satisfying `CurveTest.Test` and two families of submodules of a finite free module. Assume their spans at every meromorphic point are bounded exhaustive filtrations.

The following are equivalent.

* On every algebraic arc where a logarithmic lattice with nilpotent residue exists, the double grades of the two induced filtrations on that lattice are free.
* At every meromorphic point, the same freeness holds after passing to a power cover with nilpotent residue.

Any such power cover works. The latter condition is invariant under all nonconstant holomorphic changes of parameter fixing zero. The last clause also treats unramified lattices whose rational residue labels lie in a fixed set separated from its positive integral translates.

`BoundaryRegular.approximation` approximates the germ to arbitrarily high order while preserving all equations of its image. A pivot on a nonzero coordinate gives eventual equality of ranks, even for modules over a ring with zero divisors. Approximating lifts of generators of the special fiber then gives equality of the limiting subspaces in any fixed meromorphic frame. The normalized lattice and its residue also persist. Applying the dimension criterion separately to each intersection avoids a uniformity assumption on the approximating sequence across infinitely many filtration steps.

The test is a freeness criterion. It places no automatic admissibility condition on arbitrary mixed filtrations.
