# Rationality on actual relative Betti groups

`SharpPeriods.DeligneRational.verified` proves `Claims`.

The objects on the Betti side are Mathlib relative singular homology and its complex dual. The integral lattice consists of classes taking integral values on the image of integral homology. For scheme fibers the comparison uses the actual scheme fiber, the pointwise topological fiber, and the augmented hypercover diagram.

* `Post` proves a descent criterion for rational subspaces. One tests closure under projections of values on integral cycles by arbitrary rational linear functionals on the complex numbers. It also proves that additive operators on coefficients commute with the differential of a diagram with rational incidence weights.
* `Augment` compares these operations with Mathlib coefficient change. It evaluates relative cocycles on the images of simplices and uses perfectness on the diagram to pass from equality of values to equality modulo boundaries.
* `real` and `fiber_real` identify coefficientwise conjugation with the conjugation determined by the original integral Betti lattice. `defined` and `fiber_rational` prove rationality for the images of all subcomplexes stable under the coefficient operations.
* `fiber_columns` specializes this result to all simplicial weight steps of the available hypercovers, in every degree covered by the truncation. The result applies to arbitrary singular fibers of the geometric pairs in the statement.

Neither rationality nor compatibility with conjugation requires a Hodge theorem. Without properness or a boundary correction, the simplicial filtration of a smooth affine hypercover alone need not be Deligne's full weight filtration.
