# Algebraic tests for parametric isotopy

`SharpPeriods.RelativeBetti.Strata.verified : Claims` combines a plane isotopy theorem, simultaneous lifting in complex affine space, the corresponding theorem for arbitrary finite-type affine complex schemes, and generic homotopy equivalence of fiber inclusions over the complex line.

## What is uniform

For any finite list of polynomials in the fiber coordinates with coefficients in a finite-type complex algebra, `simultaneous` constructs a finite list of elements of the base algebra. The zero and nonzero statuses of these elements partition the Zariski space into locally closed subsets. Within any one pattern, any continuous homotopy with metric parameter space lifts to a family of ambient homeomorphisms starting at the identity. Forward and inverse maps are jointly continuous, and the homeomorphisms transport each polynomial zero locus separately. This is an existence result with no degree or cardinality estimate.

The proof uses algebraic constructibility of the tests for having a prescribed number of distinct complex roots. At each projection step it chooses a direction avoiding all nonvanishing highest homogeneous parts. One finite set of directions handles all specializations. The lower-dimensional lift preserves the number of distinct roots along each time path. The configuration extension theorem in [PeriodRelativeBettiMotion](../PeriodRelativeBettiMotion/README.md) permits collisions across parameters, which are needed even on a fixed base stratum.

## Intrinsic affine families

`affine` works with any morphism of finite-type complex algebras and finite list of regular functions on the source scheme. It uses the pointwise topology on complex characters and lifts on entire fibers. The proof adds the graph and the equations of an affine presentation to the list of polynomial labels. It does not require properness, smoothness or reducedness.

`generic_line` gives a finite exceptional set for any regular function. `Good.inserts` shows that over every disjoint contractible subset of the complex line, the actual inclusion of any fiber into the inverse image is a homotopy equivalence. `Good.localized` retains that exceptional set after inverting a polynomial in the base coordinate wherever the polynomial does not vanish. The stronger `Mobile.parallel` constructs a whole product over a contractible metric parameter space mapping into a good set.

The lifts are continuous. No assertion of algebraicity, differentiability, or semialgebraicity of the homeomorphisms is needed here.
