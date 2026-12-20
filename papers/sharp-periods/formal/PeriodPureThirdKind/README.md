# Differentials of the third kind

`SharpPeriods.PureThirdKind.verified` proves that a prescribed tuple of simple residues on a finite subset of any smooth integral projective complex curve is realizable precisely when its sum is zero. This includes the empty subset. The theorem constructs both an algebraic presentation and an analytic atlas, and works with every such choice.

The algebraic witnesses in `AlgebraicForm` are fractions of Kähler differentials on two affine charts. They agree after clearing denominators on the overlap. The order condition is analytic. The differential extends holomorphically off the marked points and has at most simple poles there. Zeros of the auxiliary denominators away from the marks are removable.

`Obstruction` and `Criterion` use the dimension-one cokernel of the Čech difference of regular one-forms. Stokes rules out a single nonzero residue. Linear algebra then identifies the kernel of the obstruction with the zero-sum hyperplane. `Period` integrates the differential on actual singular chains and computes the periods around the punctures as the residues multiplied by 2πi. The assertion of existence does not specify a unique differential.
