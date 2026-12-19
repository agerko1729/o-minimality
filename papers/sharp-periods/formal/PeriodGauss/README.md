# Arithmetic of relative de Rham cochains

`SharpPeriods.Gauss.verified` collects results on coordinate lifts, global nilpotence and analytic definability above a principal open.

* `Coordinates.Smooth.lift` constructs commuting lifts directly in a standard smooth polynomial presentation. In any of the integral étale coordinate rings covered by `Coordinates.Ordinary`, an ordinary coordinate derivative iterated a prime number of times is divisible by that prime. This follows from the product rule modulo the prime and the invertible parameter Jacobian.
* `Charts.ordinary_divisible` lifts the calculation to cochains. Local derivatives act diagonally on the coefficients of forms. The corrections from lower Čech degrees can be arbitrary additive operators. The number of levels bounds the nilpotence index.
* `Splitting.Complex.connecting` constructs the Gauss–Manin action on cocycles modulo coboundaries from the first two base degrees of the absolute differential. Its square gives the cochain and commutator identities, including the homotopy term.
* `finite_total_image` deduces finite generation from the Čech cohomology groups of fixed form degree. `Lift.Divisible.arithmetic` uses the integral image in characteristic-zero cohomology, so it needs no cohomological comparison with the special fibers.
* `Subquotient.arithmetic` and `change_basis` permit arbitrary horizontal subquotients and changes of basis. `Origin.arithmetic` and `Geometric.intrinsic` give the input to the restriction-of-scalars and regularity theorems in `PeriodDescent`.

The cochain criterion requires an integral model whose cocycle classes span and have finitely generated image, together with the first-order triangular action in local coordinates. It does not assume good reduction of a cohomology basis, global nilpotence, regular singularities, exponents, monodromy or analytic growth estimates. Construction of such a model from arbitrary geometric families is a separate question.
